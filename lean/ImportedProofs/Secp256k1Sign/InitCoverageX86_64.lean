import ImportedProofs.Secp256k1Sign.InitSpanX86_64

namespace Discv5.Init.X86_64

open X86
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64 (Covered covered_add covered_self parent_append popTrace popped_view)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state caller_enter_execution)
set_option maxRecDepth 46000
set_option maxHeartbeats 6800000

open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction release_step pop_step)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open Crypto.Poly1305.X86_64 (callerEnter move)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)


open Crypto.HMACSHA256.X86_64 (saveRegister restoreSlot releaseFrame)

open Crypto.Baseline (BorrowScope AccessEvent)
variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t : Cpu} {a : Config} {l : LinkLayout} {scope : BorrowScope}

theorem Located.covered {b : Block} (h : Located p s a t b) :
    contained f (trace (block p.link b) t) := by
  cases b
  case args e =>
    cases e <;> simp only [Located,block] at h ⊢
    case stage =>
      obtain ⟨rfl,first⟩ := h
      exact entry_range first
    case' publicKey =>
      change contained f (parentTrace keyArgs t)
      rw [keyArgs_events t h.live,h.pc]
    case' secret =>
      change contained f (parentTrace copyArgs t)
      rw [copyArgs_events t h.live,h.pc]
    case' decompress =>
      change contained f (parentTrace decompressArgs t)
      rw [decompressArgs_events t h.live,h.pc]
    case' hash =>
      change contained f (parentTrace hashArgs t)
      rw [hashArgs_events t h.live,h.pc]
    case' publicEntry =>
      change contained f (parentTrace publicArgs t)
      rw [publicArgs_events t h.live,h.pc]
    case' endpoint =>
      change contained f (parentTrace endpointArgs t)
      rw [endpointArgs_events t h.live,h.pc]
    case' build =>
      change contained f (parentTrace buildArgs t)
      rw [buildArgs_events t,h.pc]
    case' publish =>
      change contained f (parentTrace publishArgs t)
      rw [publishArgs_events t h.live,h.pc]
    case' clear =>
      change contained f (parentTrace clearArgs t)
      rw [clearArgs_events t h.live,h.pc]
    case' reseed =>
      obtain ⟨x,m⟩ := h
      rw [← x.config,← x.stage] at m
      rw [limits_events t m x.live,x.pc,x.config,x.stage]
    case' identity =>
      obtain ⟨x,m⟩ := h
      rw [← x.config] at m
      change contained f (parentTrace (timers ++ identityArgs) t)
      rw [identity_events t m x.live,x.pc,x.config,x.stage]
    all_goals simp (config := {decide := true}) [contained,inRange,covered_add,linear,
      limitsTrace,identityTrace,Frame.stage,setup,capOps,lan,timers,identityArgs,
      keyArgs,copyArgs,decompressArgs,hashArgs,publicArgs,endpointArgs,buildArgs,
      publishArgs,clearArgs,move,offset,extent,BitVec.add_assoc]
  all_goals simp only [Located] at h
  case exit => exact exit_range h.1
  case call e =>
    change contained f (parentTrace [branch p.link e] t)
    rw [call_events,h.pc,h.stack]
    cases e <;> simp (config := {decide := true}) [contained,inRange,covered_add,
      covered_self,branch,extent]
  case' checkKey =>
    change contained f (parentTrace keyTest t)
    rw [keyTest_events t h.1.live,h.1.pc]
  case' rejectKey =>
    change contained f (parentTrace rejection t)
    rw [rejection_events t h.2.1,h.1]
  case' checkBuild =>
    change contained f (parentTrace status t)
    rw [status_events t h.1.live,h.1.pc]
  case' ok =>
    change contained f (parentTrace ok t)
    rw [ok_events,h.pc]
  all_goals simp (config := {decide := true}) [contained,covered_add,linear,
    keyTest,rejection,status,ok,offset,extent,BitVec.add_assoc]

end Discv5.Init.X86_64
