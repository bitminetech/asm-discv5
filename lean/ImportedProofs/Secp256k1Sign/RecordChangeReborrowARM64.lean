import ImportedProofs.Secp256k1Sign.RecordChangeRightsARM64

import ImportedProofs.Secp256k1Sign.RecordChangeDeliveredARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : State}

open Crypto.HMACSHA256.ARM64 (writeWords_perm)

variable {t w : State} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry}



variable {u z v : State} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

open Crypto.Secp256k1.Sign.ARM64 (borrowScope)

/-- A caller may reuse the upper part of the builder frame once the builder
    returns. Those locations can change value while retaining access rights. -/
def reborrow (a : NestedBuild l base x) (q : Address) :=
  a.scope.protected q ∧
    ∀ signer : State, SignPosition (statePtr a.cpu) (workPtr a.cpu) signer →
      ¬(borrowScope false .linux (target l a.cpu.pc .sign) signer).exclusive q

theorem NestedRights {e : a.Environment} {tick y tr xs}
    (run : SignedRun s w x req a capacity used e tick y tr xs) :
    AccessFrame (reborrow a) a.cpu.mem (runDecoded RecordBuild.ARM64.leave y).mem := by
  obtain ⟨ts,fields,more,obs,seen,_⟩ := (Rejoined.scheduled run).1
  have path := seen.execution
  have room := a.loans.resources.room
  rw [(exit_effect y path.exit_path.access).memory]
  cases path with
  | decline _ first _ =>
    have stable := first.storage room
    exact ⟨fun q _ => stable.perm q,fun p k _ => stable.readable p k⟩
  | signed front _ _ sign resume _ writes _ =>
    have issued := front.signer.issued
    have pos : SignPosition (statePtr a.cpu) (workPtr a.cpu) _ :=
      ⟨issued.key,issued.hash,issued.dst,issued.stack⟩
    have keep := fun q (hq : reborrow a q) => sign.2.2.1 q hq.1 (hq.2 _ pos)
    have ram := (status_branch resume.resume.back).2.1
    constructor
    · intro q hq
      refine (writes.perm q).trans (Eq.trans ?_ (front.retained.perm q))
      rw [afterSign,ram]
      unfold Memory.perm
      rw [keep q hq]
    · intro p k span old
      apply writes.readable
      rw [afterSign,ram]
      exact (canRead_cells_eq _ _ p k (fun j hj => keep _ (span j hj))).trans
        (front.retained.readable p k old)

theorem AtBuild.emit_rights {e : a.Environment} {tick y tr xs}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y tr xs) :
    AccessFrame (reborrow a) s.mem (runDecoded RecordBuild.ARM64.leave y).mem := by
  have rights := NestedRights run
  exact ⟨fun q hq => (rights.perm q hq).trans (h.site.permission q),
    fun p k span read => rights.read p k span (h.site.readable p k read)⟩

end Discv5.RecordChange.ARM64
