import ImportedProofs.Discv5SendWhoareyouRISCV64.CallerCalls
import ImportedProofs.Discv5ReseedRISCV64.Peer

namespace Discv5.SendWhoareyou.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 18000
set_option maxHeartbeats 600000

/-- At every instruction the access list comes from the decoded scalar
    operation on the actual pre-retirement view after the peer update. -/
inductive ObservedPath (layout : TranslatedMemory) (ordinary : Addr → Prop) (initial : CPU) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) →
    List instruction → RegisterMachine → List (List Access) → Prop
  | nil (m) : ObservedPath layout ordinary initial m [] [] m []
  | cons {before next final peer peers ast tail events} {s : CPU}
      {op : Crypto.AES128CTR.RISCV64.Op}
      (view : VirtualState layout (applyPeer before peer) s)
      (retired : stepScalar.run (applyPeer before peer) = .ok (some ast) next)
      (fetched : Fetched (applyPeer before peer) op.width ast)
      (decoded : aesInstruction (op.width, ast) = some op)
      (rights : SamePermission initial s)
      (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
      (after : VirtualState layout next (op.step s))
      (frame : RAMFrame layout.owned (applyPeer before peer) next)
      (effects : NativeEffects (applyPeer before peer) next)
      (rest : ObservedPath layout ordinary initial next peers tail final events) :
      ObservedPath layout ordinary initial before (peer :: peers) (ast :: tail) final
        (op.accesses s :: events)

def ObservedJump (layout : TranslatedMemory) (ordinary : Addr → Prop) (initial : CPU) (base : Addr)
    (call : Callee) (m : RegisterMachine) (peer : Option (PeerWrite layout ordinary))
    (ast : instruction) (child : RegisterMachine) : Prop :=
  ObservedPath layout ordinary initial m [peer] [ast] child
    [[Access.fetch (base + BitVec.ofNat 64 call.site) 4]]

namespace ObservedPath
variable {initial : CPU} {layout : TranslatedMemory} {ordinary : Addr → Prop} {m t : RegisterMachine}
  {peers : List (Option (PeerWrite layout ordinary))} {asts : List instruction} {events : List (List Access)}

theorem native (path : ObservedPath layout ordinary initial m peers asts t events) :
    PeerLocalPath layout ordinary m peers asts t := by
  induction path with
  | nil => exact .nil _
  | cons _ run _ _ _ _ _ frame _ _ ih => exact .cons run frame ih

theorem length (path : ObservedPath layout ordinary initial m peers asts t events) :
    peers.length = events.length ∧ asts.length = events.length := by
  induction path with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ _ _ _ _ _ ih => simp only [List.length_cons, ih.1, ih.2, and_self]

theorem effects (path : ObservedPath layout ordinary initial m peers asts t events) :
    NativeEffects m t := by
  induction path with
  | nil => exact .refl _
  | @cons before _ _ peer _ _ _ _ _ _ _ _ _ _ _ _ _ _ effect _ ih =>
    have patch : NativeEffects before (applyPeer before peer) := by
      cases peer <;> exact ⟨rfl,rfl,rfl,rfl⟩
    exact (patch.trans effect).trans ih

end ObservedPath
end Discv5.SendWhoareyou.RISCV64
