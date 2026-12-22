import ImportedProofs.Secp256k1Sign.WhoSavedX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read Event Environment)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.SendMessage (Within)
open Discv5.Init.X86_64.KeyCall (Entry CallResources Return budget)

set_option maxHeartbeats 2900000
set_option maxRecDepth 39000
attribute [local irreducible] keyContext publicKey ephemeral invokeSite

variable {s t u v x y : Cpu} {l : LinkLayout} {i k : Input} {j : Nat}
  {sha : Val} {d : UInt32} {g f auth owner : Authority} {a b : BorrowScope} {tr xs : List Event}


variable {p q : RequestFind.X86_64.Authority} {env : Environment a} {other : Environment b} {tick start : Nat}
variable {ts : List RequestFind.X86_64.Access}


open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.HMACSHA256.X86_64 (returnSlots)
open Discv5.RecordBuild.X86_64 (popTrace)
open Discv5.RecordChange.X86_64 (finish_frame leave_view)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)

def testedKey (l : LinkLayout) (y : Cpu) := execute (block l (.test .key)) y

def badResult (l : LinkLayout) (y : Cpu) := execute (block l .exit) (testedKey l y)

def badEvents (l : LinkLayout) (i : Input) (s t x y : Cpu) :=
  keyEvents l i s t x y ++ [parentTrace (block l .exit) (testedKey l y)]

def badExit (s : Cpu) : List Event :=
  (s.rip + 593,⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩,[]) ::
    popTrace returnSlots (s.rip + 593 + 4) (s.regs.rsp - 56 + 8)

structure Invalid (l : LinkLayout) (s : Cpu) (i : Input) (y : Cpu) : Prop where
  position : (testedKey l y).rip = s.rip + 593
  branch : route i = .badKey
  correct : ∀ code, Correct i code (byteView (badResult l y).mem)
  abi : Returned s (testedKey l y) (badResult l y)
  trace : parentTrace (block l .exit) (testedKey l y) = badExit s

theorem Checked.invalid (h : Checked q a auth l s i j sha d g env tick t x y ts xs tr)
    (o : AnswerEntry q a auth l s i j sha d g)
    (access : SavedAccess s i a auth) (ret : canonical (returnPC s) = true)
    (bad : publicKey (ephemeral i) = none) : Invalid l s i y := by
  obtain ⟨test,active,selected⟩ := h.sampled.2.2.2
  have ip : (testedKey l y).rip = s.rip + 593 := by rw [testedKey,test,bad];rfl
  obtain ⟨abi,mem⟩ := finish_frame (h.saved o access) o.opening.start.live active.live ret active.stack
  obtain ⟨route,ref⟩ := route_key o.wait bad
  refine ⟨ip,route,?_,abi,?_⟩
  · intro code
    rw [badResult,testedKey,exit_decoded,mem]
    exact selected.1.correct (j := ⟨j,waiting_bound o.wait⟩) o.opening.valid o.wait h.actions ref
  · have stack : (testedKey l y).regs.rsp = s.regs.rsp - 56 := active.stack
    rw [exit_decoded,leave_view (testedKey l y) active.live,ip,stack]
    rfl

end Discv5.OnWhoareyou.X86_64
