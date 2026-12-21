import Target

open scoped BigOperators

private abbrev genA : ℕ := 18446744073709551615
private abbrev genB : ℕ := 3433683820292512484657849089280
private abbrev genC : ℕ := 542101086242752217003726400434970855712890624
private abbrev genD : ℕ := 5607005320601059253161325667991103602003892399764752527847859167616581809464320

private abbrev width : ℕ := 18766804522483320
private abbrev height : ℕ := 60
private abbrev cutWidth : ℕ := 743739614142711
private abbrev cutHeight : ℕ := 55
private abbrev leftCost : ℕ := 1876955259190588010127036672
private abbrev rightCost : ℕ := 1624801557131671352222750464

private abbrev largestGap : ℕ :=
  89712085129616948050581210687857751501532734569517079716383754034869371143906561

private abbrev otherCornerGap : ℕ :=
  89712085129616948050581210687857724239739670810568198618806083040837346235160321

private def inSemigroup (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, n = genA * a + genB * b + genC * c + genD * d

-- Keep the lattice rectangle with its upper right corner removed.
private def inShape (x y : ℕ) : Prop :=
  x < width ∧ y < height ∧ (x < width - cutWidth ∨ y < height - cutHeight)

private def weight (x y z : ℕ) : ℕ := genB * x + genC * y + genD * z

private theorem inSemigroup_add {m n : ℕ}
    (hm : inSemigroup m) (hn : inSemigroup n) : inSemigroup (m + n) := by
  obtain ⟨a,b,c,d,rfl⟩ := hm
  obtain ⟨e,f,g,h,rfl⟩ := hn
  exact ⟨a+e,b+f,c+g,d+h, by simp only [Nat.mul_add]; ac_rfl⟩

-- Each move trades part of the weight for a positive multiple of genA.
private theorem reducePair (x y : ℕ) :
    ∃ u v t, inShape u v ∧ genB * x + genC * y = genB * u + genC * v + genA * t := by
  let value := genB * x + genC * y
  change ∃ u v t, inShape u v ∧ value = genB * u + genC * v + genA * t
  have go (n : ℕ) : ∀ a b : ℕ, n = genB * a + genC * b →
      ∃ u v t, inShape u v ∧ n = genB * u + genC * v + genA * t := by
    intro a b eq
    induction n using Nat.strong_induction_on generalizing a b with
    | h n ih =>
      by_cases hshape : inShape a b
      · exact ⟨a,b,0,hshape, by simpa using eq⟩
      · unfold inShape at hshape
        by_cases hx : width ≤ a
        · let a' := a - width
          let b' := b + cutHeight
          let m := genB * a' + genC * b'
          have step : n = m + genA * leftCost := by
            have ea : a = a' + width := (Nat.sub_add_cancel hx).symm
            have rel : genB * width = genC * cutHeight + genA * leftCost := by decide
            calc
              n = genB * a + genC * b := eq
              _ = genB * a' + (genC * cutHeight + genA * leftCost) + genC * b := by
                rw [ea, Nat.mul_add, rel]
              _ = _ := by dsimp only [m,b']; ring
          have lt : m < n := by rw [step]; exact Nat.lt_add_of_pos_right (by decide)
          obtain ⟨u,v,t,shape,ht⟩ := ih m lt a' b' rfl
          refine ⟨u,v,t+leftCost,shape,?_⟩
          rw [step, ht, Nat.mul_add genA t leftCost, Nat.add_assoc]
        · by_cases hy : height ≤ b
          · let a' := a + cutWidth
            let b' := b - height
            let m := genB * a' + genC * b'
            have step : n = m + genA * rightCost := by
              have eb : b = b' + height := (Nat.sub_add_cancel hy).symm
              have rel : genC * height = genB * cutWidth + genA * rightCost := by decide
              calc
                n = genB * a + genC * b := eq
                _ = genB * a + (genC * b' + (genB * cutWidth + genA * rightCost)) := by
                  rw [eb, Nat.mul_add, rel]
                _ = _ := by dsimp only [m,a']; ring
            have lt : m < n := by rw [step]; exact Nat.lt_add_of_pos_right (by decide)
            obtain ⟨u,v,t,shape,ht⟩ := ih m lt a' b' rfl
            refine ⟨u,v,t+rightCost,shape,?_⟩
            rw [step,ht,Nat.mul_add genA t rightCost,Nat.add_assoc]
          · have hcorner : width - cutWidth ≤ a ∧ height - cutHeight ≤ b := by omega
            let a' := a - (width - cutWidth)
            let b' := b - (height - cutHeight)
            let m := genB * a' + genC * b'
            have step : n = m + genA * (leftCost + rightCost) := by
              have ea : a = a' + (width - cutWidth) := (Nat.sub_add_cancel hcorner.1).symm
              have eb : b = b' + (height - cutHeight) := (Nat.sub_add_cancel hcorner.2).symm
              have rel : genB * (width - cutWidth) + genC * (height - cutHeight) =
                  genA * (leftCost + rightCost) := by decide
              calc
                n = genB * a + genC * b := eq
                _ = m + (genB * (width - cutWidth) + genC * (height - cutHeight)) := by
                  rw [ea,eb]
                  unfold m
                  ring
                _ = _ := by rw [rel]
            have lt : m < n := by rw [step]; exact Nat.lt_add_of_pos_right (by decide)
            obtain ⟨u,v,t,shape,ht⟩ := ih m lt a' b' rfl
            refine ⟨u,v,t+(leftCost+rightCost),shape,?_⟩
            rw [step,ht,Nat.mul_add genA t (leftCost+rightCost),Nat.add_assoc]
  exact go value x y rfl

-- The relation for 17 copies of genD gives the third coordinate its own radix.
private theorem normalForm {n : ℕ} (hn : inSemigroup n) :
    ∃ x y z t, inShape x y ∧ z < 17 ∧ n = weight x y z + genA * t := by
  obtain ⟨a,b,c,d,rfl⟩ := hn
  let aq := a + 876769914330117941075490560 * (d / 17)
  let bq := b + 12256793152550691 * (d / 17)
  let cq := c + 175832686687394374245278569787490940 * (d / 17)
  have glue : genA * a + genB * b + genC * c + genD * d =
      genA * aq + genB * bq + genC * cq + genD * (d % 17) := by
    have ed : d = d % 17 + 17 * (d / 17) := (Nat.mod_add_div d 17).symm
    have rel : genD * 17 = genA * 876769914330117941075490560 +
        genB * 12256793152550691 + genC * 175832686687394374245278569787490940 := by decide
    calc
      _ = genA * a + genB * b + genC * c + genD * (d % 17 + 17 * (d / 17)) := by
        exact congrArg (fun q : ℕ => genA*a + genB*b + genC*c + genD*q) ed
      _ = genA * a + genB * b + genC * c +
          (genD * (d % 17) + (genD * 17) * (d / 17)) := by ring
      _ = _ := by rw [rel]; dsimp only [aq,bq,cq]; ring
  obtain ⟨x,y,t,shape,ht⟩ := reducePair bq cq
  refine ⟨x,y,d % 17,aq+t,shape,Nat.mod_lt _ (by decide),?_⟩
  rw [glue,add_assoc (genA * aq), ht,weight,Nat.mul_add genA aq t]
  ring

-- The two integer coordinates i and j are obtained from the inverse lattice matrix.
private theorem pairUnique {x y u v : ℕ}
    (hxy : inShape x y) (huv : inShape u v) (k : ℤ)
    (h : 201981401193677204979873475840 * ((x : ℤ) - u) +
      31888299190750130411983905907939462100758272 * ((y : ℤ) - v) =
      1085102592571150095 * k) :
    x = u ∧ y = v := by
  let dx : ℤ := (x : ℤ) - u
  let dy : ℤ := (y : ℤ) - v
  change 201981401193677204979873475840 * dx +
      31888299190750130411983905907939462100758272 * dy =
      1085102592571150095 * k at h
  let i : ℤ := 406837268550925863 * k
      - 75728840869335805672559425788 * dx
      - 11955872772139581073921191841102558560974695 * dy
  let j : ℤ := 969740588752481260 * k
      - 180507874786746951272109885351 * dx
      - 28498114596040521044352240770377382836310520 * dy
  have hi : 60 * dx + 743739614142711 * dy = 1085102592571150095 * i := by
    dsimp [i]
    linear_combination 406837268550925863 * h
  have hj : 55 * dx + 18766804522483320 * dy = 1085102592571150095 * j := by
    dsimp [j]
    linear_combination 969740588752481260 * h
  have hdx : dx = 18766804522483320 * i - 743739614142711 * j := by
    have eq : (1085102592571150095 : ℤ) *
        (dx - (18766804522483320 * i - 743739614142711 * j)) = 0 := by
      linear_combination 18766804522483320 * hi - 743739614142711 * hj
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by decide))
  have hdy : dy = 60 * j - 55 * i := by
    have eq : (1085102592571150095 : ℤ) * (dy - (60 * j - 55 * i)) = 0 := by
      linear_combination 60 * hj - 55 * hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by decide))
  clear h hi hj
  clear_value i j
  have hdx' : dx = (x : ℤ) - u := rfl
  have hdy' : dy = (y : ℤ) - v := rfl
  clear_value dx dy
  obtain ⟨hx,hy,hcorner⟩ := hxy
  obtain ⟨hu,hv,hcorner'⟩ := huv
  change x < 18766804522483320 at hx
  change u < 18766804522483320 at hu
  change y < 60 at hy
  change v < 60 at hv
  change x < 18023064908340609 ∨ y < 5 at hcorner
  change u < 18023064908340609 ∨ v < 5 at hcorner'
  have bounds : -(18766804522483320 : ℤ) < dx ∧ dx < 18766804522483320 ∧
      -(60 : ℤ) < dy ∧ dy < 60 := by
    clear hdx hdy hcorner hcorner'
    omega
  have hij : i = j := by
    clear hdx' hdy' hx hu hy hv hcorner hcorner'
    obtain ⟨dxlo,dxhi,dylo,dyhi⟩ := bounds
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · by_cases hi₀ : 0 ≤ i
      · have : 60 ≤ dy := by
          calc
            60 ≤ 60 * (j-i) + 5 * i := by
              have hd : 1 ≤ j-i := by omega
              linarith
            _ = dy := by rw [hdy]; ring
        omega
      · have : dx ≤ -18766804522483320 := by
          calc
            dx = 18023064908340609 * i - 743739614142711 * (j-i) := by
              rw [hdx]
              ring
            _ ≤ -18766804522483320 := by
              have hd : 1 ≤ j-i := by omega
              have hi₁ : i ≤ -1 := by omega
              linarith
        omega
    · by_cases hj₀ : 0 ≤ j
      · have : 18766804522483320 ≤ dx := by
          calc
            18766804522483320 ≤ 18766804522483320 * (i-j) + 18023064908340609*j := by
              have hd : 1 ≤ i-j := by omega
              linarith
            _ = dx := by rw [hdx]; ring
        omega
      · have : dy ≤ -60 := by
          calc
            dy = 5 * j - 55 * (i-j) := by rw [hdy]; ring
            _ ≤ -60 := by
              have hd : 1 ≤ i-j := by omega
              have hj₁ : j ≤ -1 := by omega
              linarith
        omega
  subst j
  have hdx'' : dx = 18023064908340609 * i := by rw [hdx]; ring
  have hdy'' : dy = 5*i := by rw [hdy]; ring
  clear hdx hdy
  have hi0 : i = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hx' : dx ≤ -18023064908340609 := by linarith [show i ≤ -1 by omega]
      have hy' : dy ≤ -5 := by linarith [show i ≤ -1 by omega]
      clear hdx'' hdy''
      omega
    · have hx' : 18023064908340609 ≤ dx := by linarith [show 1 ≤ i by omega]
      have hy' : 5 ≤ dy := by linarith [show 1 ≤ i by omega]
      clear hdx'' hdy''
      omega
  simp only [hi0, mul_zero] at hdx'' hdy''
  clear hcorner hcorner'
  omega

private theorem shapeUnique {x y z u v w : ℕ}
    (hxy : inShape x y) (huv : inShape u v) (hz : z < 17) (hw : w < 17)
    (k : ℤ) (hk : (weight x y z : ℤ) - weight u v w = (genA : ℤ) * k) :
    x = u ∧ y = v ∧ z = w := by
  have h :
      3433683820292512484657849089280 * ((x : ℤ) - u) +
      542101086242752217003726400434970855712890624 * ((y : ℤ) - v) +
      5607005320601059253161325667991103602003892399764752527847859167616581809464320 *
        ((z : ℤ) - w) = 18446744073709551615 * k := by
    simp only [weight, Nat.cast_add, Nat.cast_mul, genA, genB, genC, genD, Nat.cast_ofNat] at hk
    linear_combination hk
  have hzDiv : (z : ℤ) - w = 17 *
      (201981401193677204979873475840 * ((x : ℤ) - u) +
      31888299190750130411983905907939462100758272 * ((y : ℤ) - v) +
      329823842388297603127136803999476682470817199986161913402815245153916577027313 *
        ((z : ℤ) - w) - 1085102592571150095 * k) := by
    linear_combination -h
  generalize (201981401193677204979873475840 * ((x : ℤ) - u) +
      31888299190750130411983905907939462100758272 * ((y : ℤ) - v) +
      329823842388297603127136803999476682470817199986161913402815245153916577027313 *
        ((z : ℤ) - w) - 1085102592571150095 * k) = q at hzDiv
  have he : z = w := by
    clear hk h hxy huv k
    omega
  subst w
  have hpair :
      201981401193677204979873475840 * ((x : ℤ) - u) +
      31888299190750130411983905907939462100758272 * ((y : ℤ) - v) =
      1085102592571150095 * k := by
    have eq : (17 : ℤ) *
        (201981401193677204979873475840 * ((x : ℤ) - u) +
        31888299190750130411983905907939462100758272 * ((y : ℤ) - v) -
        1085102592571150095 * k) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by decide))
  obtain ⟨e₁,e₂⟩ := pairUnique hxy huv k hpair
  exact ⟨e₁,e₂,rfl⟩

-- Congruent normal representatives coincide. A positive subtraction gives a gap.
private theorem gapFrom {n x y z a : ℕ}
    (hxy : inShape x y) (hz : z < 17) (ha : 0 < a)
    (h : weight x y z = n + genA * a) :
    ¬ inSemigroup n := by
  intro hn
  obtain ⟨u,v,w,t,huv,hw,ht⟩ := normalForm hn
  have eq : (weight x y z : ℤ) - weight u v w = (genA : ℤ) * (a + t) := by
    have h' := congrArg (fun n : ℕ => (n : ℤ)) h
    have ht' := congrArg (fun n : ℕ => (n : ℤ)) ht
    push_cast at h' ht'
    linear_combination h' + ht'
  obtain ⟨rfl,rfl,rfl⟩ := shapeUnique hxy huv hz hw _ eq
  have : 0 < genA * a := Nat.mul_pos (by decide) ha
  omega

private theorem largestGap_missing : ¬ inSemigroup largestGap := by
  refine gapFrom (x := 18023064908340608) (y := 59) (z := 16) (a := 1) ?_ ?_ ?_ ?_ <;>
    first | (unfold inShape; decide) | decide

private theorem otherCornerGap_missing : ¬ inSemigroup otherCornerGap := by
  refine gapFrom (x := 18766804522483319) (y := 4) (z := 16) (a := 1) ?_ ?_ ?_ ?_ <;>
    first | (unfold inShape; decide) | decide

private theorem difference_missing : ¬ inSemigroup (largestGap - otherCornerGap) := by
  refine gapFrom (x := 18023064908340609) (y := 0) (z := 0) (a := leftCost)
    ?_ ?_ ?_ ?_ <;> first | (unfold inShape; decide) | decide

private theorem weight_le {x y z : ℕ} (hxy : inShape x y) (hz : z < 17) :
    weight x y z ≤ largestGap + genA := by
  obtain ⟨hx,hy,hcorner⟩ := hxy
  rcases hcorner with hcut | hcut <;>
    simp only [weight, largestGap, genA, genB, genC, genD, width, height, cutWidth,
      cutHeight] at hx hy hcut ⊢ <;> omega

-- A positive generator combination congruent to one supplies every residue.
private theorem above_mem (n : ℕ) (hn : largestGap < n) : inSemigroup n := by
  let factor := 4863301879786760589808073879750945424727894067434470850776577
  have padded : inSemigroup (n + genA * (factor * n)) := by
    refine ⟨0,1030549276241458400*n,122423831785828014*n,16*n,?_⟩
    dsimp [factor,genA,genB,genC,genD]
    ring
  obtain ⟨x,y,z,t,hxy,hz,ht⟩ := normalForm padded
  have bound := weight_le hxy hz
  have ht' : factor * n ≤ t := by
    simp only [genA, largestGap] at ht bound hn
    omega
  refine ⟨t - factor * n,x,y,z,?_⟩
  calc
    n = weight x y z + genA * (t - factor * n) := by
      simp only [genA] at ht ⊢
      omega
    _ = _ := by unfold weight; ac_rfl

private theorem allGenerators (a : ℕ) (ha : 0 < a) : inSemigroup (a^64 - 1) := by
  by_cases hh : a < 18
  · interval_cases a
    · exact ⟨0, 0, 0, 0, by decide⟩
    · exact ⟨1, 0, 0, 0, by decide⟩
    · exact ⟨0, 1, 0, 0, by decide⟩
    · exact ⟨18446744073709551617, 0, 0, 0, by decide⟩
    · exact ⟨0, 0, 1, 0, by decide⟩
    · exact ⟨1176100449230395699825932033, 18500885367015412, 116685, 0, by decide⟩
    · exact ⟨1334098487040151423794789120, 3831230436714462, 2250060885, 0, by decide⟩
    · exact ⟨185503787908420930113328385, 11099914329243180, 11579208923655, 0, by decide⟩
    · exact ⟨1493642959656226129755719168, 4785617451645451, 21749051748734015, 0, by decide⟩
    · exact ⟨1, 0, 18446744073709551616, 0, by decide⟩
    · exact ⟨1190048882991532256436759296, 13018100474042124, 8223402973462504911270, 0, by decide⟩
    · exact ⟨1180583396577380672861465089, 16480796515067146, 2155358266712729780735480, 0, by decide⟩
    · exact ⟨975203706819533151815429376, 4809262334636016, 361654830447929708536533010, 0, by decide⟩
    · exact ⟨559853303286143845419150081, 18209000299358835, 41506298580936026770710351100, 0, by decide⟩
    · exact ⟨0, 1, 3433683820292512484657849089281, 0, by decide⟩
    · exact ⟨123031191516034024378714113, 11213230868838744, 213598703592091008239502170616880, 0, by decide⟩
    · exact ⟨0, 0, 0, 1, by decide⟩
  · apply above_mem
    have hpow := Nat.pow_le_pow_left (show 18 ≤ a by omega) 64
    have hnum : largestGap + 1 < 18^64 := by decide
    omega

private def represents (j n : ℕ) : Prop :=
  ∃ f : Fin j → ℕ, (∀ i, 0 < f i) ∧ j + n = ∑ i, f i ^ 64

private theorem represents_add {j k n m : ℕ}
    (h : represents j n) (h' : represents k m) : represents (j+k) (n+m) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,he'⟩ := h'
  refine ⟨Fin.addCases f g, ?_, ?_⟩
  · apply Fin.addCases
    · intro i
      simpa only [Fin.addCases_left] using hf i
    · intro i
      simpa only [Fin.addCases_right] using hg i
  · rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    omega

private theorem represents_zero (j : ℕ) : represents j 0 := by
  refine ⟨fun _ => 1, fun _ => Nat.zero_lt_one, ?_⟩
  simp

private theorem represents_generator (a : ℕ) (ha : 0 < a) :
    represents 1 (a^64-1) := by
  refine ⟨fun _ => a, fun _ => ha, ?_⟩
  have hp := Nat.one_le_pow 64 a ha
  simp only [Fin.sum_univ_one]
  omega

private theorem represents_multiple (a : ℕ) (ha : 0 < a) (k : ℕ) :
    represents k ((a^64-1)*k) := by
  induction k with
  | zero => simpa using represents_zero 0
  | succ k ih =>
    simpa only [Nat.mul_succ] using represents_add ih (represents_generator a ha)

private theorem semigroup_represents {n : ℕ} (hn : inSemigroup n) (j : ℕ) :
    ∃ k, j ≤ k ∧ represents k n := by
  obtain ⟨a,b,c,d,rfl⟩ := hn
  have h₂ := represents_multiple 2 (by decide) a
  have h₃ := represents_multiple 3 (by decide) b
  have h₅ := represents_multiple 5 (by decide) c
  have h₁₇ := represents_multiple 17 (by decide) d
  change represents a (genA*a) at h₂
  change represents b (genB*b) at h₃
  change represents c (genC*c) at h₅
  change represents d (genD*d) at h₁₇
  refine ⟨a+b+c+d+j, by omega, ?_⟩
  simpa only [Nat.add_zero] using
    represents_add (represents_add (represents_add (represents_add h₂ h₃) h₅) h₁₇)
      (represents_zero j)

private theorem represented_inSemigroup {j n : ℕ} (hn : represents j n) :
    inSemigroup n := by
  obtain ⟨f,hf,he⟩ := hn
  have hsum : inSemigroup (∑ i, (f i ^ 64 - 1)) := by
    classical
    suffices ∀ s : Finset (Fin j), inSemigroup (∑ i ∈ s, (f i ^ 64 - 1)) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0,0,0,0,by simp⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact inSemigroup_add (allGenerators _ (hf i)) ih
  have hsum_eq : (∑ i, (f i ^ 64 - 1)) + j = ∑ i, f i ^ 64 := by
    calc
      _ = (∑ i : Fin j, (f i ^ 64 - 1)) + ∑ _i : Fin j, 1 := by simp
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (Nat.one_le_pow 64 _ (hf i))
  have : n = ∑ i, (f i ^ 64 - 1) := by omega
  rwa [this]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro h
  obtain ⟨B,hBF,⟨J,_,hJ⟩,a,hmax,hcard⟩ := h 6 (by decide)
  change ∀ j : ℕ, J ≤ j → B = {s : ℕ | 0 < s ∧ ¬ represents j s} at hJ
  have hgaps (n : ℕ) : n ∈ B ↔ 0 < n ∧ ¬ inSemigroup n := by
    constructor
    · intro hb
      have hpositive : 0 < n := by
        have hjb := hb
        rw [hJ J le_rfl] at hjb
        exact hjb.1
      refine ⟨hpositive, ?_⟩
      intro hs
      obtain ⟨j,hj,hr⟩ := semigroup_represents hs J
      have hb' : 0 < n ∧ ¬ represents j n := by
        rw [hJ j hj] at hb
        exact hb
      exact hb'.2 hr
    · intro hn
      rw [hJ J le_rfl]
      exact ⟨hn.1, fun hr => hn.2 (represented_inSemigroup hr)⟩
  have f_mem : largestGap ∈ B := (hgaps _).2 ⟨by decide, largestGap_missing⟩
  have b_le {n : ℕ} (hn : n ∈ B) : n ≤ largestGap := by
    by_contra! h
    exact (hgaps _).1 hn |>.2 (above_mem _ h)
  have a_eq : a = largestGap := le_antisymm (b_le hmax.1) (hmax.2 f_mem)
  let gaps := hBF.toFinset
  let whole := Finset.range (largestGap+1)
  let nongaps := whole \ gaps
  let reflect := fun m : ℕ => largestGap - m
  have memGaps (n : ℕ) : n ∈ gaps ↔ n ∈ B := hBF.mem_toFinset
  have sub : gaps ⊆ whole := by
    intro n hn
    have hbound := b_le ((memGaps _).1 hn)
    exact Finset.mem_range.mpr (by omega)
  have image_sub : nongaps.image reflect ⊆ gaps := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hm',hnot⟩ := Finset.mem_sdiff.mp hm
    have mle := Finset.mem_range.mp hm'
    have ms : inSemigroup m := by
      by_cases mp : 0 < m
      · by_contra hms
        exact hnot ((memGaps _).2 ((hgaps _).2 ⟨mp,hms⟩))
      · have : m = 0 := by omega
        subst m
        exact ⟨0,0,0,0,by decide⟩
    have mlt : m < largestGap := by
      by_contra! hmge
      have : m = largestGap := by omega
      exact hnot ((memGaps _).2 (this ▸ f_mem))
    apply (memGaps _).2
    refine (hgaps _).2 ⟨by dsimp [reflect]; omega, ?_⟩
    intro h
    have eq : m + reflect m = largestGap := by dsimp [reflect]; omega
    exact largestGap_missing (eq ▸ inSemigroup_add ms h)
  -- The other corner and its reflection are both gaps.
  have strict : nongaps.image reflect ⊂ gaps := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨image_sub, ?_⟩
    intro same
    have member : otherCornerGap ∈ gaps :=
      (memGaps _).2 ((hgaps _).2 ⟨by decide, otherCornerGap_missing⟩)
    rw [← same] at member
    obtain ⟨m,hm,he⟩ := Finset.mem_image.mp member
    obtain ⟨_,hnot⟩ := Finset.mem_sdiff.mp hm
    have meq : m = largestGap - otherCornerGap := by
      dsimp [reflect] at he
      have : 0 < otherCornerGap := by decide
      omega
    exact hnot ((memGaps _).2 ((hgaps _).2 ⟨by rw [meq]; decide, meq ▸ difference_missing⟩))
  have inj : Set.InjOn reflect (↑nongaps : Set ℕ) := by
    intro m hm n hn hmn
    have hm' := Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hm)).1
    have hn' := Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hn)).1
    dsimp [reflect] at hmn
    omega
  have lt := Finset.card_lt_card strict
  rw [Finset.card_image_of_injOn inj] at lt
  have total := Finset.card_sdiff_add_card_eq_card sub
  change nongaps.card + gaps.card = whole.card at total
  change nongaps.card + gaps.card = (Finset.range (largestGap + 1)).card at total
  rw [Finset.card_range] at total
  rw [a_eq, Set.ncard_eq_toFinset_card B hBF] at hcard
  change largestGap = 2 * gaps.card - 1 at hcard
  omega
