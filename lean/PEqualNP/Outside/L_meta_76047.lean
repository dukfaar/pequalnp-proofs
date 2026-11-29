import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76047_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 6]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [22, 25]⟩, ⟨.or, [19, 26]⟩], 27⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : Monotone2 witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

end PEqualNP.Outside.L_meta_76047_aux

theorem PEqualNP.Outside.L_meta_76047 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53309027102 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_76047_aux.witness, PEqualNP.Outside.L_meta_76047_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
