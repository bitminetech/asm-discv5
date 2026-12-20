import ImportedProofs.Secp256k1Sign.StagesRISCV64

namespace Discv5.IDSign.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (WrapperFetchPermission)
open Discv5.LogDistance.RISCV64 (Site)

private def registerOnly : Op → Bool
  | .add .. | .addi .. | .auipc .. => true
  | _ => false

private theorem registerOnly_effect (s : CPU) (op : Op) (width : Nat)
    (supported : registerOnly op = true) :
    ((⟨op, width⟩ : Instruction).step s).mem = s.mem ∧ op.accesses s = [] := by
  cases op <;> first | exact ⟨rfl, rfl⟩ | contradiction

private def registerSite (site : Site) : Bool :=
  ((scalarOp site.instr).map registerOnly).getD false

private theorem registerSite_projection {site : Site} {op : Op}
    (supported : registerSite site = true) (projection : scalarOp site.instr = some op) :
    registerOnly op = true := by
  simpa only [registerSite, projection, Option.map_some, Option.getD_some] using supported

private theorem registerSites_memory {s : CPU} {block : List Site}
    (supported : block.all registerSite = true) :
    (block.foldl advanceSite s).mem = s.mem := by
  induction block generalizing s with
  | nil => rfl
  | cons site rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at supported
    simp only [List.foldl_cons, ih supported.2, advanceSite]
    cases projection : scalarOp site.instr with
    | none => rfl
    | some op => exact (registerOnly_effect s op site.encoding.width
        (registerSite_projection supported.1 projection)).1

private theorem argument_sites_registerOnly (edge : Edge) (linked : LinkLayout) :
    (edge.arguments linked).all registerSite = true := by
  cases edge <;> cases linked <;> decide +kernel

theorem argument_fetch_of_loaded (edge : Edge) (linked : LinkLayout) (base : Addr) (s : CPU)
    (start : s.pc = base + BitVec.ofNat 64 edge.setupOffset)
    (loaded : ∀ site ∈ edge.arguments linked,
      let pc := base + BitVec.ofNat 64 site.offset
      pc.toNat % 2 = 0 ∧ WrapperFetchPermission { s with pc := pc } ∧
        instructionBits s.mem pc = site.encoding.fetchResult) :
    FetchForBlock s (edge.arguments linked) := by
  have allowed := List.all_eq_true.mp (argument_sites_registerOnly edge linked)
  have memory (i : Fin (edge.arguments linked).length) :
      (((edge.arguments linked).take i.val).foldl advanceSite s).mem = s.mem := by
    apply registerSites_memory
    rw [List.all_eq_true]
    intro site member
    exact allowed site (List.mem_of_mem_take member)
  constructor
  · intro i
    rw [argument_pc_before edge linked base s start i]
    exact (loaded _ (List.getElem_mem _)).1
  · intro i
    obtain ⟨_, fetch, _⟩ := loaded (edge.arguments linked)[i.val] (List.getElem_mem _)
    constructor
    · simpa only [argument_pc_before edge linked base s start i, memory i] using fetch.word
    · simpa only [argument_pc_before edge linked base s start i, memory i] using fetch.low
    · simpa only [argument_pc_before edge linked base s start i, memory i] using fetch.high
  · intro i
    dsimp only
    rw [argument_pc_before edge linked base s start i, memory i]
    exact (loaded _ (List.getElem_mem _)).2.2
  · intro i op projected
    dsimp only
    let atStep := ((edge.arguments linked).take i.val).foldl advanceSite s
    have noAccess := (registerOnly_effect atStep op (edge.arguments linked)[i.val].encoding.width
      (registerSite_projection (allowed _ (List.getElem_mem _)) projected)).2
    intro a member
    change a ∈ op.accesses atStep at member
    simp only [noAccess, List.not_mem_nil] at member

end Discv5.IDSign.RISCV64
