import Proofs.Discv5ShellReceiveMacOSX86CleanupRoute

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Cleanup

open Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}

variable {base stop : Val}


def closeImage := intelImages[19]

theorem close_member : closeImage ∈ intelImages :=
  List.getElem_mem (by decide : 19 < intelImages.length)

structure CloseResult where
  value : Val
  errno : UInt32

def CloseResult.reply (r : CloseResult) (p : ProcessView) (m : Mem) : Return :=
  ⟨r.value,setErrno p m r.errno⟩

def closeTrace (u : Cpu) :=
  [observe u (importedCall closeImage)] ++ stubTrace (beforeService closeImage u) closeImage

structure CloseRun (base stop : Val) (exports : String → Val) (p : ProcessView) (u : Cpu)
    (fd : UInt32) (abi : NativeVolatile) (r : CloseResult) (tr : List Access) (v : Cpu) : Prop where
  trace : tr = closeTrace u
  transfer : Segment base stop u [observe u (importedCall closeImage)] (beforeService closeImage u)
  stub : ImportedExec base closeImage (beforeService closeImage u)
    (stubTrace (beforeService closeImage u) closeImage) (serviceState closeImage exports u)
  symbol : (serviceState closeImage exports u).rip = exports Service.closeQueue.symbol
  call : request .closeQueue (serviceState closeImage exports u) = .close fd
  returned : v = resume (serviceState closeImage exports u) abi (r.reply p (serviceState closeImage exports u).mem)

structure Back (u v : Cpu) : Prop extends Saved u v where
  live : v.ms = none
  pc : v.rip = u.mem.readSize .q u.regs.rsp
  stack : v.regs.rsp = u.regs.rsp+8

theorem tail_close (a : Code base stop) (h : Point base exports u 937)
    {fd : UInt32} (arg : descriptor u = fd) (p : ProcessView) (abi : NativeVolatile) (r : CloseResult) :
    ∃ tr v, CloseRun base stop exports p u fd abi r tr v ∧ tr.length = 2 ∧ Back u v ∧
      v.mem = setErrno p u.mem r.errno := by
  obtain ⟨code,pos⟩ := import_instruction closeImage close_member
  have path := h.retire a _ pos _ code
  have target := a.target _ close_member
  have stepEq : beforeService closeImage u = u.setRip (rebaseAddress base closeImage.trampoline) := by
    rw [beforeService,import_execution base closeImage u h.live h.site target,if_pos (by rfl)]
  have stub : ImportedExec base closeImage (beforeService closeImage u)
      (stubTrace (beforeService closeImage u) closeImage) (serviceState closeImage exports u) := by
    unfold serviceState
    rw [stepEq]
    generalize targetEq : rebaseAddress base closeImage.trampoline = pc
    exact resolved_transfer (s := u.setRip pc) (base := base) (exports := exports) (i := closeImage)
      h.imports close_member h.live (by exact targetEq.symm)
  have arg' : request .closeQueue (serviceState closeImage exports u) = .close fd := by
    rw [serviceState,stepEq,← arg];rfl
  refine ⟨_,_,⟨rfl,path,stub,rfl,arg',rfl⟩,rfl,?_⟩
  rw [serviceState,stepEq]
  generalize rebaseAddress base closeImage.trampoline = pc
  generalize exports closeImage.symbol = addr
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,h.live,rfl,rfl⟩,rfl⟩

def DirectRun (base stop : Val) (exports : String → Val) (p : ProcessView) (u : Cpu)
    (fd : UInt32) (abi : NativeVolatile) (r : CloseResult) (tr : List Access) (v : Cpu) :=
  ∃ pre w tail, tr = pre ++ tail ∧ Segment base stop u pre w ∧
    CloseRun base stop exports p w fd abi r tail v

theorem direct (h : Point base exports u 916) (a : Code base stop)
    (ptr : u.mem.readSize .q (u.regs.rdi+48) = 0)
    (fd : u.mem.readSize .d u.regs.rdi = q.fd.toBitVec)
    (p : ProcessView) (abi : NativeVolatile) (r : CloseResult) :
    ∃ tr v, DirectRun base stop exports p u q.fd.toUInt32 abi r tr v ∧ tr.length = 6 ∧
      Back u v ∧ v.mem = setErrno p u.mem r.errno := by
  obtain ⟨pre,w,k,body,point,saved,stack,mem,_,arg⟩ := dispatch h a ptr fd
  rw [if_pos rfl] at point
  obtain ⟨tail,v,call,n,post,write⟩ := tail_close a point arg p abi r
  exact ⟨_,v,⟨pre,w,tail,rfl,body,call⟩,by simp [k,n],
    ⟨saved.trans post.toSaved,post.live,by rw [post.pc,mem,stack],by rw [post.stack,stack]⟩,
    by rw [write,mem]⟩

end Cleanup

end Discv5.ShellReceive.MacOS.X86_64
