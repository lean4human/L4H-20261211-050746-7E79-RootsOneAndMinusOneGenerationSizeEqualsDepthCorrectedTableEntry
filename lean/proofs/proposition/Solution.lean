import Target

open Polynomial

private noncomputable abbrev x : SiblingRing := AdjoinRoot.root _

private theorem root_sq : x ^ 2 = 1 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C (1 : ℤ))
  exact sub_eq_zero.mp (by simpa [x] using h)

private noncomputable def encode (ab : ℕ × ℕ) : SiblingRing :=
  (ab.1 : SiblingRing) + (ab.2 : SiblingRing) * x

private theorem encode_injective : Function.Injective encode := by
  let plus : SiblingRing →+* ℤ := AdjoinRoot.lift (RingHom.id ℤ) 1 (by simp)
  let minus : SiblingRing →+* ℤ := AdjoinRoot.lift (RingHom.id ℤ) (-1) (by norm_num)
  have hplus : plus x = 1 := AdjoinRoot.lift_root ..
  have hminus : minus x = -1 := AdjoinRoot.lift_root ..
  intro a b he
  have hp := congrArg plus he
  have hm := congrArg minus he
  simp only [encode, map_add, map_mul, map_natCast, hplus, mul_one] at hp
  simp only [encode, map_add, map_mul, map_natCast, hminus, mul_neg, mul_one] at hm
  exact Prod.ext (by omega) (by omega)

private theorem encode_succ (a b : ℕ) : encode (a + 1, b) = encode (a, b) + 1 := by
  simp only [encode, Nat.cast_add, Nat.cast_one]
  ring

private theorem encode_swap (a b : ℕ) : encode (b, a) = x * encode (a, b) := by
  simp only [encode]
  rw [mul_add]
  have h : x * ((b : SiblingRing) * x) = b := by
    calc
      _ = (b : SiblingRing) * x ^ 2 := by ring
      _ = b := by rw [root_sq, mul_one]
  rw [h]
  ring

private def depth (ab : ℕ × ℕ) : ℕ :=
  ab.1 + ab.2 + if ab.2 = 0 then 0 else 1

private theorem reach_iff (n : ℕ) (z : SiblingRing) :
    z ∈ bkmReach x n ↔ ∃ ab : ℕ × ℕ, depth ab ≤ n ∧ encode ab = z := by
  induction n generalizing z with
  | zero =>
    change z = 0 ↔ _
    constructor
    · rintro rfl
      exact ⟨(0, 0), by simp [depth], by simp [encode]⟩
    · rintro ⟨⟨a, b⟩, h, rfl⟩
      simp only [depth] at h
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      simp [ha, hb, encode]
  | succ n ih =>
    rw [bkmReach, Set.mem_union, Set.mem_union]
    constructor
    · rintro ((hz | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
      · obtain ⟨ab, hab, rfl⟩ := (ih z).mp hz
        exact ⟨ab, by omega, rfl⟩
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := (ih w).mp hw
        refine ⟨(a + 1, b), ?_, encode_succ a b⟩
        simp only [depth] at hab ⊢
        omega
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := (ih w).mp hw
        refine ⟨(b, a), ?_, encode_swap a b⟩
        simp only [depth] at hab ⊢
        split <;> omega
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      by_cases hle : depth (a, b) ≤ n
      · exact Or.inl (Or.inl ((ih _).mpr ⟨(a, b), hle, rfl⟩))
      · cases a with
        | zero =>
          have hb : b ≠ 0 := by
            intro hz
            subst b
            exact hle (by simp [depth])
          have hpred : depth (b, 0) ≤ n := by
            simp [depth, hb] at hab
            simpa [depth] using (show b ≤ n by omega)
          exact Or.inr ⟨encode (b, 0), (ih _).mpr ⟨(b, 0), hpred, rfl⟩,
            (encode_swap b 0).symm⟩
        | succ a =>
          have hpred : depth (a, b) ≤ n := by
            simp only [depth] at hab ⊢
            omega
          exact Or.inl (Or.inr ⟨encode (a, b), (ih _).mpr ⟨(a, b), hpred, rfl⟩,
            (encode_succ a b).symm⟩)

private theorem generation_image (n : ℕ) :
    bkmGen x (n + 1) = encode '' {ab | depth ab = n + 1} := by
  ext z
  change (z ∈ bkmReach x (n + 1) ∧ z ∉ bkmReach x n) ↔ _
  rw [reach_iff, reach_iff]
  constructor
  · rintro ⟨⟨ab, hab, rfl⟩, hn⟩
    exact ⟨ab, by
      change depth ab = n + 1
      have h : ¬ depth ab ≤ n := fun hl => hn ⟨ab, hl, rfl⟩
      omega, rfl⟩
  · rintro ⟨ab, hab, rfl⟩
    change depth ab = n + 1 at hab
    refine ⟨⟨ab, by omega, rfl⟩, ?_⟩
    rintro ⟨ab', hlt, he⟩
    have h := encode_injective he
    subst ab'
    omega

private def generationPoint (n : ℕ) (i : Fin (n + 1)) : ℕ × ℕ :=
  (if i.val = 0 then n + 1 else n - i.val, i.val)

private theorem depth_image (n : ℕ) :
    {ab : ℕ × ℕ | depth ab = n + 1} = generationPoint n '' Set.univ := by
  ext ab
  rcases ab with ⟨a, b⟩
  change depth (a, b) = n + 1 ↔ ∃ i : Fin (n + 1), i ∈ Set.univ ∧ generationPoint n i = (a, b)
  constructor
  · intro h
    have hb : b < n + 1 := by
      simp only [depth] at h
      split at h <;> omega
    refine ⟨⟨b, hb⟩, Set.mem_univ _, ?_⟩
    apply Prod.ext
    · change (if b = 0 then n + 1 else n - b) = a
      simp only [depth] at h
      by_cases hz : b = 0 <;> simp [hz] at h ⊢ <;> omega
    · rfl
  · rintro ⟨i, _, he⟩
    rw [← he]
    have hi := i.isLt
    simp only [generationPoint, depth]
    by_cases h : i.val = 0
    · simp [h]
    · simp [h]
      omega

private theorem count_succ (n : ℕ) : bkmG x (n + 1) = n + 1 := by
  unfold bkmG
  rw [generation_image, Set.ncard_image_of_injective _ encode_injective, depth_image,
    Set.ncard_image_of_injective _ (fun i j h =>
      Fin.ext (congrArg Prod.snd h)), Set.ncard_univ, Nat.card_fin]

theorem wishpool_solution : wishpool_target_prop := by
  have h (n : ℕ) (hn : 1 ≤ n) : bkmG x n = n := by
    cases n with
    | zero => omega
    | succ n => exact count_succ n
  refine ⟨by simp [bkmG, bkmGen], h, ?_, count_succ 2⟩
  intro n hn
  rw [h n (by omega), h (n - 1) (by omega), h (n - 2) (by omega)]
  omega
