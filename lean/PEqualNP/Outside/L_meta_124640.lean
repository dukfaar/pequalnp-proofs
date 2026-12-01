import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124640_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [16, 19]⟩], 20⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

end PEqualNP.Outside.L_meta_124640_aux

theorem PEqualNP.Outside.L_meta_124640 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494764 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_124640_aux.witness, PEqualNP.Outside.L_meta_124640_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
