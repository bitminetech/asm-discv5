import Proofs.Discv5ShellReceiveMacOSX86FreeClose

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}

variable {poll : PairPollResult due origin} {socket flags : BitVec 16}


open Discv5.ShellReceive (Event)
variable {event : Event}

open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellReceive (received)
variable {g : Grants} {table : DescriptorTable}

variable {p x y : Val} {size : Nat}

variable {fd : Val} {bytes : Nat → BitVec 8}

variable {result : SelectCompletion due origin} {fdReady timerReady : Bool}


structure FreeSpace (s : Cpu) (p : ProcessView) : Prop where
  ret : ∀ i < 8, ApartBytes p.errnoAddress (sp s-8+BitVec.ofNat 64 i) 4
  spill : ∀ i < 8, ApartBytes p.errnoAddress (sp s-16+BitVec.ofNat 64 i) 4
  head : ∀ i < 8, WordApart (sp s-16) (p.thread+8+BitVec.ofNat 64 i)
  next : ∀ i < 8, WordApart (sp s-24) (p.thread+8+BitVec.ofNat 64 i)

theorem spill_pc (x : Val) : x-8-8 = x-16 := by
  simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem helper_pc (x : Val) : x-8-8-8 = x-24 := by
  simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem below (p : Val) (n i : Nat) (lo : 8 ≤ n) (hi : n ≤ 24) (small : i < 216) :
    WordApart (p-BitVec.ofNat 64 n) (p+BitVec.ofNat 64 i) := by
  intro j hj eq
  have eq' : p+BitVec.ofNat 64 (i+n) = p+BitVec.ofNat 64 j := by
    rw [BitVec.ofNat_add,← BitVec.add_assoc,eq,BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 j),← BitVec.add_assoc,BitVec.sub_add_cancel]
  rw [BitVec.add_right_inj] at eq'
  have size := congrArg BitVec.toNat eq'
  simp only [BitVec.toNat_ofNat] at size
  omega

theorem Outside.scratch {z : Val} (h : Outside s process z) :
    Cleanup.OutsideFrame process (sp s-8) z :=
  ⟨by rw [spill_pc];exact h.spill,by rw [helper_pc];exact h.helper,h.tls⟩

theorem free_space (a : Layout s process) (area : FreeSpace s process) :
    Cleanup.Scratch s.rip process (sp s-8) := by
  refine ⟨fun i hi => (a.protectedArea.text i hi).scratch,
    fun item h i hi => (a.protectedArea.stub item h i hi).scratch,
    fun item h i hi => (a.protectedArea.slot item h i hi).scratch,?_,?_⟩
  · intro i hi
    refine ⟨link_below _ i (by omega),?_,area.ret i hi⟩
    rw [spill_pc (sp s-8)]
    exact below (sp s-8) 16 i (by decide) (by decide) (by omega)
  · rw [spill_pc];exact area.spill

theorem free_frame (a : Layout s process) (area : FreeSpace s process)
    (d : Cleanup.Changes process (sp s-8) m n) : Delta s process m n := by
  refine ⟨fun z h => d z h.scratch,?_,?_⟩
  · intro off len lo hi i fit
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    refine d _ ⟨?_,?_,a.tls _ (by omega)⟩
    · rw [spill_pc];exact below (sp s) 16 _ (by decide) (by decide) (by omega)
    · rw [helper_pc];exact below (sp s) 24 _ (by decide) (by decide) (by omega)
  · apply read_word_unchanged
    intro i hi
    exact d _ ⟨by rw [spill_pc];exact area.head i hi,
      by rw [helper_pc];exact area.next i hi,a.threadTLS i hi⟩

def BufferCall (s u : Cpu) (exports : String → Val) (p : ProcessView) (q : Queue) (ptr : Val)
    (free : Cleanup.FreeABI) (abi : ReleaseABI) (tr : List Access) (v : Cpu) :=
  ∃ pre tail, tr = pre ++ tail ∧ Segment s.rip (continuation s) u pre (cleanupChild s u) ∧
    Cleanup.FreeClose s.rip (continuation s) exports p (cleanupChild s u) ptr q.fd.toUInt32
      free abi.close abi.result tail v

theorem buffer_call (a : Layout s process) (t : CleanupTargets s) (area : FreeSpace s process)
    (h : At s exports u 635) (d : Detached s process old q p u.mem) (nonzero : p ≠ 0)
    (arg : u.regs.rdi = sp s+160) (free : Cleanup.FreeABI) (abi : ReleaseABI) :
    ∃ tr v, BufferCall s u exports process q p free abi tr v ∧ tr.length = 12 ∧
      At s exports v 640 ∧ Detached s process old q p v.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 := by
  obtain ⟨pre,k,run,point,ptr,fd,ret,mem⟩ := cleanup_child a t h d arg
  have top : (cleanupChild s u).regs.rsp = sp s-8 := congrArg (fun z => z-8) h.stack
  have scratch : Cleanup.Scratch s.rip process (cleanupChild s u).regs.rsp := by
    rw [top];exact free_space a area
  obtain ⟨tail,v,body,n,post,write⟩ :=
    Cleanup.free_close point ⟨a.outside,t.close,a.target⟩ scratch ptr nonzero fd free abi.close abi.result
  rw [top,mem] at write
  have delta := free_frame a area write
  have frame := (pushed_frame s 635 u.mem process).trans delta.outside
  have stack : v.regs.rsp = u.regs.rsp := post.stack.trans (BitVec.sub_add_cancel _ _)
  have ctx := preserved_context a h.toContext frame post.live post.df stack post.bx post.event
  exact ⟨_,v,⟨pre,tail,rfl,run,body⟩,by simp [k,n],⟨ctx,post.pc.trans ret⟩,
    (d.keep ((QueueFrame.refl _ _ _).push a 635)).keep delta.queue,post.error,post.ready⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
