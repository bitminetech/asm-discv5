import ImportedProofs.Secp256k1Sign.RecordProducedRISCV64
import ImportedProofs.Secp256k1Sign.RecordStoreRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPBytes.RISCV64 (link textRegion)

variable {s t u : CPU} {a b c d n : RegisterMachine} {layout : TranslatedMemory} {p : Placement}
    {xs : List RLPHeader.RISCV64.Access} {ys : List RLPBytes.RISCV64.Access}
    {plan env : Policy layout p} {tick now : Nat}

open Discv5.Reseed.RISCV64 (applyHistory_system applyHistory_frame)
variable {initial v : CPU} {entered start f : RegisterMachine} {events : List Copy.RISCV64.Access}

open Discv5.Reseed.RISCV64 (NativeEffects)
attribute [local irreducible] reference

abbrev storeTick (l : LinkLayout) (tick : Nat) := tick + (slice l 69 5).length
abbrev copyTick (l : LinkLayout) (tick : Nat) := storeTick l tick + (slice l 74 3).length + 1

structure ExitPoint (l : LinkLayout) (state work : Address) (x : Input) (sk : Vector UInt8 32)
    (m : Arm64.Memory) (out : CPU) : Prop where
  pc : out.pc = linkedAddress l + 0xfa
  stack : out.reg 2 + 112 = work
  result : EndResult m out.mem state (out.reg 10) x sk

inductive Publication (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (state work : Address) (x : Input) (sig : ByteArray) (plan : Policy layout p) (tick : Nat)
    (s : CPU) (start : RegisterMachine) : CPU → RegisterMachine → List Copy.RISCV64.Access → Prop where
  | reject {a} (big : 300 < (wire x sig).length)
      (guard : Segment layout p l plan tick s (slice l 69 5) start a) :
      Publication layout p l state work x sig plan tick s start (execute recordGuard s) a []
  | release {a b c d f u out events} (small : (wire x sig).length ≤ 300)
      (guard : Segment layout p l plan tick s (slice l 69 5) start a)
      (setup : Dispatch layout p l .publish plan (storeTick l tick) (execute recordGuard s) (slice l 74 3) a b)
      (entry : u = publishing l (execute recordGuard s))
      (view : VirtualState layout b u) (args : PublishArgs l s u state work (wire x sig))
      (copy : Transfer layout p (linkedAddress l + relative l .publish) b c
        u.mem (wire x sig) events plan (copyTick l tick))
      (after : VirtualState layout (resumeAt plan (copyTick l tick) events c) out)
      (effects : NativeEffects b (resumeAt plan (copyTick l tick) events c))
      (zero : Segment layout p l plan (copyTick l tick + events.length) out (slice l 78 1)
        (resumeAt plan (copyTick l tick) events c) f)
      (atZero : out.pc = linkedAddress l + 0xf8)
      (frame : out.reg 2 = s.reg 2)
      (memory : out.mem = published s.mem state (wire x sig))
      (eq : d = execute successOps out) :
      Publication layout p l state work x sig plan tick s start d f events

theorem Writable.permitted (w : Writable l state initial) (ready : Ready layout p l initial entered s start) :
    (Access.write (state + 184) .double).permitted s.mem = true := by
  have len := w.length
  simp only [Access.permitted,Arm64.Memory.canWrite,Bool.and_eq_true,Crypto.ARM64.Imported.allPerm_true_iff] at len ⊢
  refine ⟨len.1,?_⟩
  intro j hj
  rw [← ready.perms]
  exact len.2 j hj

theorem ready_commit (os : LoopPlatform layout p l state work initial entered)
    (w : Writable l state initial) (h : Candidate m s.mem state work x sk sig)
    (small : (wire x sig).length ≤ 300) (top : s.reg 2 + 112 = work)
    (entry : u = publishing l (execute recordGuard s))
    (args : PublishArgs l s u state work (wire x sig))
    (ready : Ready layout p l initial entered u b)
    (loan : CopyLoan layout p (linkedAddress l + relative l .publish) ⟨work,2112⟩ ⟨state,2096⟩ b)
    (guard : Segment layout p l plan tick s (slice l 69 5) start a)
    (setup : Dispatch layout p l .publish plan (storeTick l tick) (execute recordGuard s) (slice l 74 3) a b) :
    ∃ cpu f events, Publication layout p l state work x sig plan tick s start cpu f events ∧
      Ready layout p l initial entered cpu f ∧ ExitPoint l state work x sk m cpu := by
  obtain ⟨c,events,out,copy,after,eff,sys,pc,sp,mem,done⟩ :=
    final_commit h small args ready.view loan plan (copyTick l tick)
  have same : out.mem = u.mem.writeBytes (state + 192) (wire x sig) := by rw [mem,args.store];rfl
  have atZero := ready.copied os w after (sys.trans (applyHistory_system _ _))
    (copy.frame.trans (applyHistory_frame _ _)) small same
  obtain ⟨path,ip,ram,stack,zero⟩ := success_step atZero.caller pc
  obtain ⟨f,ran,last,_⟩ := atZero.linear os path ram _
    (window_length plan (copyTick l tick + events.length) _)
  refine ⟨_,_,events,.release small guard setup entry ready.view args copy after eff ran pc sp mem rfl,last,ip,?_,?_⟩
  · rw [stack,sp];exact top
  · rw [ram,zero];exact done

theorem Produced.finish
    (h : Produced layout p l state work x sk m sig initial entered plan tick s start v f xs ys events)
    (os : LoopPlatform layout p l state work initial entered) (w : Writable l state initial)
    (loan : ∀ a b, Ready layout p l initial entered a b →
      PublishArgs l v a state work (wire x sig) → (wire x sig).length ≤ 300 →
      CopyLoan layout p (linkedAddress l + relative l .publish) ⟨work,2112⟩ ⟨state,2096⟩ b) :
    ∃ out last trace, Publication layout p l state work x sig plan (payloadTick l tick xs ys + events.length)
        v (resumeAt plan (payloadTick l tick xs ys) events f) out last trace ∧
      Ready layout p l initial entered out last ∧ ExitPoint l state work x sk m out := by
  cases h with
  | run _ _ _ _ _ _ ready candidate cursor pc top ptr =>
    have endPtr : v.reg 10 = v.reg 2 + 1920 + BitVec.ofNat 64 (wire x sig).length := by
      rw [cursor,← top,BitVec.add_assoc (v.reg 2)];rfl
    obtain ⟨steps,same,sp,st,guard⟩ := final_guard candidate ready.caller pc endPtr
    let now := payloadTick l tick xs ys + events.length
    obtain ⟨k,ran,next,_⟩ := ready.linear os steps same _ (window_length plan now _)
    rcases guard with ⟨big,ip,done⟩ | ⟨small,ip,count⟩
    · exact ⟨_,_,[],.reject big ran,next,ip,by rw [sp];exact top,done⟩
    obtain ⟨localSteps,site,store,stack,_,dst,src,len⟩ :=
      publish_call next.caller ip (by rw [st,ptr];exact w.permitted next)
    rw [st,ptr,count] at store
    rw [st,ptr] at dst
    rw [sp] at stack src
    rw [count] at len
    have args := jump_publish (bs := wire x sig) (s := v) (work := work) site (store.trans
      (congrArg (fun mem : Arm64.Memory => mem.write64 (state + 184) (BitVec.ofNat 64 (wire x sig).length)) same))
      stack dst (by rw [src,← top,BitVec.add_assoc];rfl) len
    obtain ⟨z,dispatch,atCall⟩ := next.publish_dispatch (bs := wire x sig) os w localSteps site store plan
      (storeTick l now)
    exact ready_commit os w candidate small top rfl args atCall (loan _ _ atCall args small) ran dispatch

theorem ExitPoint.sign_error (result : SignResult state work x sk m s.mem (s.reg 10))
    (rc : s.reg 10 ≠ 0) (pc : s.pc = linkedAddress l + (if s.reg 10 = 0 then 0xb4 else 0xfa))
    (top : s.reg 2 + 112 = work) : ExitPoint l state work x sk m s := by
  rw [if_neg rc] at pc
  exact ⟨pc,top,(result.failure rc).1⟩

theorem ExitPoint.too_long (h : Measured l state work x sk initial s)
    (big : 233 < (payload x).length) : ExitPoint l state work x sk initial.mem s :=
  ⟨(h.decline big).1,h.stack,(h.decline big).2⟩
end Discv5.RecordBuild.RISCV64
