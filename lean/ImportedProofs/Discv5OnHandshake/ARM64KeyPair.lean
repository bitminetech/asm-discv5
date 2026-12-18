import ImportedProofs.Discv5OnHandshake.ARM64KeyRun
import ImportedProofs.Discv5OnHandshake.ARM64PartyRun

namespace Discv5.OnHandshake.ARM64

open SendMessage (Layout)
open DeriveKeys.ARM64 (Derived LinkLayout Public inputs buffers requirements_iff)
open Discv5.Copy.ARM64 (Observation PublicEq)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {base : Word} {l : Layout} {q q' : Pointers}
  {j : Nat} {s t u v : Arm64.State} {k : LinkLayout} {i i' : Input}
  {side : Party}

theorem party_pair {xs ys : List Observation}
    (call : AtChild base l q side.port s) (other : AtChild base l q' side.port u)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (work' : q'.work = l.scratch.base) (state' : q'.state = l.state)
    (left : Copied base l q side s t xs)
    (right : Copied base l q' side u v ys) : xs = ys := by
  obtain ⟨dst,src,len⟩ := party_args call work state
  obtain ⟨dst',src',len'⟩ := party_args other work' state'
  have publicArgs : PublicEq s u :=
    ⟨call.pc.trans other.pc.symm,dst.trans dst'.symm,src.trans src'.symm,
      congrArg BitVec.toNat (len.trans len'.symm),call.sp.trans other.sp.symm,
      call.link.trans other.link.symm⟩
  exact (_root_.ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _
    left.entry right.entry publicArgs left.run right.run).1


/-- Only the public peer encoding and the disclosed success status are
    compared here. The private scalar, challenge and IDs may differ. -/
theorem key_pair {xs ys : List Crypto.ARM64.Imported.InstructionObservation}
    (call : AtChild base l q .derive s) (other : AtChild base l q' .derive u)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (work' : q'.work = l.scratch.base) (state' : q'.state = l.state)
    (slot : q.slot = (OnMessagePacket.challengeSlot l j).base)
    (slot' : q'.slot = (OnMessagePacket.challengeSlot l j).base)
    (publicData : DeriveKeys.Disclosure (derivation i j) (derivation i' j))
    (left : Derived k base l q i j s t xs)
    (right : Derived k base l q' i' j u v ys) : xs = ys := by
  obtain ⟨a,_,_,entry,data,run⟩ := left.model
  obtain ⟨b,_,_,entry',data',run'⟩ := right.model
  have pub : Public a.cpu b.cpu := by
    refine ⟨?_,?_,?_,?_,by rw [data,data']; exact publicData⟩
    all_goals rw [entry,entry']
    · exact call.pc.trans other.pc.symm
    · exact call.sp.trans other.sp.symm
    · exact call.link.trans other.link.symm
    · exact (key_arguments call work state slot).trans (key_arguments other work' state' slot').symm
  have proof := requirements_iff.mp _root_.ARM64.discv5_derive_keys.equal k
  exact proof.publicTrace a b _ _ _ _ _ _ _ _ run run' pub

end Discv5.OnHandshake.ARM64
