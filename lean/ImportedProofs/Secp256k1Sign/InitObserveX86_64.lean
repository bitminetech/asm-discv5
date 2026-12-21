import ImportedProofs.Secp256k1Sign.InitLimitEventsX86_64
import ImportedProofs.Secp256k1Sign.InitFrameEventsX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Discv5.RecordBuild.X86_64 (parent_append)

set_option maxRecDepth 42000
set_option maxHeartbeats 5000000

def observedBlock (l : LinkLayout) (j : Journey) (b : Block) := trace (block l b) (j b)

variable {f : Frame} {p : LeafPlan f} {s t u v : Cpu} {a b : Config}

theorem Located.local_events {r : Block} (h : Located p s a u r) (k : Located p t b v r) :
    trace (block p.link r) u = trace (block p.link r) v := by
  cases r with
  | args e =>
    cases e <;> simp only [Located,block] at h k ⊢
    case stage =>
      obtain ⟨rfl,left⟩ := h
      obtain ⟨rfl,right⟩ := k
      have shared := left.matchFrame.trans right.matchFrame.symm
      have pc : u.rip = v.rip := congrArg Frame.base shared
      have sp : u.regs.get .rsp - 2216 = v.regs.get .rsp - 2216 := congrArg Frame.sp shared
      exact prepare_public pc (by bv_omega) left.live right.live
    case publicKey =>
      change parentTrace keyArgs u = parentTrace keyArgs v
      rw [keyArgs_events u h.live,keyArgs_events v k.live,h.pc,k.pc]
    case secret =>
      change parentTrace copyArgs u = parentTrace copyArgs v
      rw [copyArgs_events u h.live,copyArgs_events v k.live,h.pc,k.pc]
    case decompress =>
      change parentTrace decompressArgs u = parentTrace decompressArgs v
      rw [decompressArgs_events u h.live,decompressArgs_events v k.live,h.pc,k.pc]
    case hash =>
      change parentTrace hashArgs u = parentTrace hashArgs v
      rw [hashArgs_events u h.live,hashArgs_events v k.live,h.pc,k.pc]
    case reseed =>
      obtain ⟨x,m⟩ := h
      obtain ⟨y,n⟩ := k
      rw [← x.config,← x.stage] at m
      rw [← y.config,← y.stage] at n
      rw [limits_events u m x.live,limits_events v n y.live,
        x.pc,y.pc,x.config,y.config,x.stage,y.stage]
    case identity =>
      obtain ⟨x,m⟩ := h
      obtain ⟨y,n⟩ := k
      rw [← x.config] at m
      rw [← y.config] at n
      change parentTrace (timers ++ identityArgs) u = parentTrace (timers ++ identityArgs) v
      rw [identity_events u m x.live,identity_events v n y.live,
        x.pc,y.pc,x.config,y.config,x.stage,y.stage]
    case publicEntry =>
      change parentTrace publicArgs u = parentTrace publicArgs v
      rw [publicArgs_events u h.live,publicArgs_events v k.live,h.pc,k.pc]
    case endpoint =>
      change parentTrace endpointArgs u = parentTrace endpointArgs v
      rw [endpointArgs_events u h.live,endpointArgs_events v k.live,h.pc,k.pc]
    case build =>
      change parentTrace buildArgs u = parentTrace buildArgs v
      rw [buildArgs_events u,buildArgs_events v,h.pc,k.pc]
    case publish =>
      change parentTrace publishArgs u = parentTrace publishArgs v
      rw [publishArgs_events u h.live,publishArgs_events v k.live,h.pc,k.pc]
    case clear =>
      change parentTrace clearArgs u = parentTrace clearArgs v
      rw [clearArgs_events u h.live,clearArgs_events v k.live,h.pc,k.pc]
  | call e =>
    simp only [Located] at h k
    change parentTrace [branch p.link e] u = parentTrace [branch p.link e] v
    rw [call_events,call_events,h.pc,k.pc,h.stack,k.stack]
  | checkKey =>
    simp only [Located] at h k
    change parentTrace keyTest u = parentTrace keyTest v
    rw [keyTest_events u h.1.live,keyTest_events v k.1.live,h.1.pc,k.1.pc]
  | checkBuild =>
    simp only [Located] at h k
    change parentTrace status u = parentTrace status v
    rw [status_events u h.1.live,status_events v k.1.live,h.1.pc,k.1.pc]
  | rejectKey =>
    simp only [Located] at h k
    change parentTrace rejection u = parentTrace rejection v
    rw [rejection_events u h.2.1,rejection_events v k.2.1,h.1,k.1]
  | ok =>
    simp only [Located] at h k
    change parentTrace ok u = parentTrace ok v
    rw [ok_events u,ok_events v,h.pc,k.pc]
  | exit =>
    simp only [Located] at h k
    exact exit_public (h.1.pc.trans k.1.pc.symm) (h.1.stack.trans k.1.stack.symm)
      h.1.live k.1.live

end Discv5.Init.X86_64
