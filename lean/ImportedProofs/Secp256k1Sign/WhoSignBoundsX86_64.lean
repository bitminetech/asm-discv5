import ImportedProofs.Secp256k1Sign.WhoPlainScopeX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view Protected protect)
open Discv5.RecordBuild.X86_64 (parent_append Covered covered_add covered_self reported EventsSafe)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t u v : Cpu} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.X86_64.Access} {a : Authority}

variable {K : HandshakePlan} {H : AuthPlan} {idx : Fin 32}
    {pt : Vector UInt8 33} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}

def KdfStates.localEvents (w : KdfStates) (l : LinkLayout) (t : Cpu) :=
  identityEvents l t w.first w.second ++ [parentTrace (block l (.test .derived)) w.out]

def AuthStates.localEvents (w : AuthStates) (l : LinkLayout) (t : Cpu) :=
  invokeEvents l .sign t ++ [parentTrace (block l (.test .signed)) w.out]

theorem KdfPath.inside {w : KdfStates} (a : KdfPath l K s i idx pt t w) :
    X86_64.bounded s i (w.localEvents l t) := by
  obtain ⟨_,_,_,run⟩ := a.run
  rw [KdfStates.localEvents,bounded_append,derived_events _ _ run.result.live,run.result.pc,a.copies.copies.derive.back]
  refine ⟨a.copies.inside,?_⟩
  simp (config := {decide := true}) [-Prod.forall,X86_64.bounded,contained,covered_add,checkStatus,BitVec.add_assoc]

theorem AuthPath.inside {w : AuthStates} (a : AuthPath l H s i idx pt keys t w) :
    X86_64.bounded s i (w.localEvents l t) := by
  obtain ⟨c,_,_,eq,_,_,_,post⟩ := a.call
  rw [AuthStates.localEvents,bounded_append,signed_events _ _ post.live,post.pc,eq,a.site.call.back]
  refine ⟨(plain_sign l).inside a.site.ip a.before.active.stack a.before.active.live,?_⟩
  simp (config := {decide := true}) [-Prod.forall,X86_64.bounded,contained,covered_add,checkStatus,BitVec.add_assoc]

end Discv5.OnWhoareyou.X86_64
