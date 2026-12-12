import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentWhole

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite fetchGranules dataTrace)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def isData : Access → Bool
  | .fetch .. => false
  | _ => true

theorem accesses_data (op : Op) (s : CPU) : (op.accesses s).filter isData = op.accesses s := by
  cases op <;> rfl

theorem accesses_length (op : Op) (s t : CPU) : (op.accesses s).length = (op.accesses t).length := by
  cases op <;> rfl

theorem fetch_not_data (pc : Addr) (width : Nat) : (fetchGranules pc width).filter isData = [] := by
  unfold fetchGranules
  split <;> try rfl
  split <;> rfl

theorem joined_access_public {layoutA layoutB : TranslatedMemory} {ordinaryA ordinaryB : Addr → Prop}
    {linked : LinkedImage} {base : Addr} {x y u v : RegisterMachine}
    {leftPeers : List (Option (PeerWrite layoutA ordinaryA))} {rightPeers : List (Option (PeerWrite layoutB ordinaryB))}
    {block : List Site} {a b : List Access}
    (left : ScheduledLocal layoutA ordinaryA linked base x leftPeers block a u)
    (right : ScheduledLocal layoutB ordinaryB linked base y rightPeers block b v)
    (publicData : a.filter isData = b.filter isData) :
    a = b := by
  induction left generalizing y rightPeers b v with
  | nil => cases right; rfl
  | @cons before next final peer peers site tail rem s op _ location _ _ _ _ _ _ ih =>
    cases right with
    | @cons _ nextB _ peerB restB _ _ remB t opB _ locationB _ _ _ _ _ pathB =>
      have opEq : op = opB := Option.some.inj (location.projection.symm.trans locationB.projection)
      subst opB
      have pc := location.atPC.trans locationB.atPC.symm
      simp only [List.filter_append, fetch_not_data, accesses_data, List.nil_append] at publicData
      have lengths := accesses_length op s t
      have front : op.accesses s = op.accesses t := by
        have eq := congrArg (List.take (op.accesses s).length) publicData
        rw [List.take_left, lengths, List.take_left] at eq
        exact eq
      have behind : rem.filter isData = remB.filter isData := by
        rw [front] at publicData
        exact List.append_cancel_left publicData
      rw [pc, front, ih pathB behind]

abbrev ProjectsAll (sites : List Site) : Prop :=
  (sites.all fun s => (scalarOp s.instr).isSome) = true

theorem data_of_observations (s : CPU) (block : List Site) (every : ProjectsAll block) :
    (wrapperObservations s block).filter isData = Discv5.Reseed.RISCV64.dataTrace (block.filterMap projectedInstruction) s := by
  induction block generalizing s with
  | nil => rfl
  | cons site rest ih =>
    have both : (scalarOp site.instr).isSome = true ∧ ProjectsAll rest := by
      simpa only [ProjectsAll, List.all_cons, Bool.and_eq_true] using every
    have defined := both.1
    cases projected : scalarOp site.instr with
    | none => simp [projected] at defined
    | some op =>
      have tail : ProjectsAll rest := both.2
      simp only [wrapperObservations, projected, List.filter_append, fetch_not_data, List.nil_append, accesses_data]
      change op.accesses s ++ (wrapperObservations ((⟨op, site.encoding.width⟩ : Instruction).step s) rest).filter isData = _
      rw [ih _ tail]
      simp [projectedInstruction, projected, Discv5.Reseed.RISCV64.dataTrace]

theorem prologue_scalar (linked : LinkedImage) : ProjectsAll (prologue linked) := by
  cases linked <;> decide +kernel

theorem before_copy_scalar (linked : LinkedImage) : ProjectsAll (beforeCopy linked) := by
  cases linked <;> decide +kernel

theorem before_open_scalar (linked : LinkedImage) : ProjectsAll (beforeOpen linked) := by
  cases linked <;> decide +kernel

theorem restore_scalar (linked : LinkedImage) : ProjectsAll (restore linked) := by
  cases linked <;> decide +kernel

theorem reject_scalar (linked : LinkedImage) : ProjectsAll [rejectStatusSite linked] := by
  cases linked <;> decide +kernel

theorem finish_scalar (linked : LinkedImage) : ProjectsAll [finalReturnSite linked] := by
  cases linked <;> decide +kernel

#print axioms joined_access_public
#print axioms data_of_observations
end Discv5.MessageDecrypt.RISCV64
