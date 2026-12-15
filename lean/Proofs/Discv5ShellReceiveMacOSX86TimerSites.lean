import Proofs.Discv5ShellReceiveMacOSX86TimerFrame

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


structure Site (pc : Nat) (op : Service) where
  image : Image UInt8
  member : image ∈ intelImages
  offsetPC : image.callOffset = pc
  symbol : image.symbol = op.symbol
  service : serviceAt pc = some op
  normal : image.callOffset ≠ 937
  slot : Slot
  position : offset slot = pc

namespace Site

def disable : Site 80 .cancellationState :=
  ⟨intelImages[0],List.getElem_mem (by decide : 0 < intelImages.length),
    rfl,rfl,rfl,by decide +kernel,20,by decide +kernel⟩

def openQueue : Site 85 .openQueue :=
  ⟨intelImages[1],List.getElem_mem (by decide : 1 < intelImages.length),
    rfl,rfl,rfl,by decide +kernel,21,by decide +kernel⟩

def thread : Site 105 .currentThread :=
  ⟨intelImages[2],List.getElem_mem (by decide : 2 < intelImages.length),
    rfl,rfl,rfl,by decide +kernel,25,by decide +kernel⟩

def enable : Site 194 .cancellationState :=
  ⟨intelImages[3],List.getElem_mem (by decide : 3 < intelImages.length),
    rfl,rfl,rfl,by decide +kernel,38,by decide +kernel⟩

def arm : Site 304 .armQueue :=
  ⟨intelImages[4],List.getElem_mem (by decide : 4 < intelImages.length),
    rfl,rfl,rfl,by decide +kernel,54,by decide +kernel⟩

def pair : Site 383 .poll :=
  ⟨intelImages[5],List.getElem_mem (by decide : 5 < intelImages.length),
    rfl,rfl,rfl,by decide +kernel,68,by decide +kernel⟩

def disableAllocate : Site 433 .cancellationState :=
  ⟨intelImages[6],List.getElem_mem (by decide : 6 < intelImages.length),
    rfl,rfl,rfl,by decide +kernel,78,by decide +kernel⟩

def allocate : Site 476 .allocateSet :=
  ⟨intelImages[7],List.getElem_mem (by decide : 7 < intelImages.length),
    rfl,rfl,rfl,by decide +kernel,86,by decide +kernel⟩

def enableSelect : Site 523 .cancellationState :=
  ⟨intelImages[8],List.getElem_mem (by decide : 8 < intelImages.length),
    rfl,rfl,rfl,by decide +kernel,96,by decide +kernel⟩

def selectWait : Site 547 .select :=
  ⟨intelImages[9],List.getElem_mem (by decide : 9 < intelImages.length),
    rfl,rfl,rfl,by decide +kernel,102,by decide +kernel⟩

def allocationErrno : Site 580 .errnoPointer :=
  ⟨intelImages[10],List.getElem_mem (by decide : 10 < intelImages.length),
    rfl,rfl,rfl,by decide +kernel,110,by decide +kernel⟩

def timerErrno : Site 590 .errnoPointer :=
  ⟨intelImages[11],List.getElem_mem (by decide : 11 < intelImages.length),
    rfl,rfl,rfl,by decide +kernel,113,by decide +kernel⟩

def disableRelease : Site 602 .cancellationState :=
  ⟨intelImages[12],List.getElem_mem (by decide : 12 < intelImages.length),
    rfl,rfl,rfl,by decide +kernel,117,by decide +kernel⟩

def restore : Site 649 .cancellationState :=
  ⟨intelImages[13],List.getElem_mem (by decide : 13 < intelImages.length),
    rfl,rfl,rfl,by decide +kernel,125,by decide +kernel⟩

def openErrno : Site 667 .errnoPointer :=
  ⟨intelImages[14],List.getElem_mem (by decide : 14 < intelImages.length),
    rfl,rfl,rfl,by decide +kernel,130,by decide +kernel⟩

end Site

theorem At.loans (h : At s exports u pc) (a : Layout s process) (site : Site pc op) :
    ServiceLoans s u exports site.image := by
  refine ⟨h.stable,h.live,by rw [site.offsetPC,h.site],?_,a.target _ site.member,?_,?_⟩
  · rw [h.site,← site.position]
    exact a.outside site.slot
  · rw [h.stack]; exact a.separate
  · rw [h.stack]; exact a.protectedArea.map (fun _ x => x.link)

def stackRequest (op : Service) (u : Cpu) : NativeRequest :=
  request op {u with regs := {u.regs with rsp := u.regs.rsp - 8}}

theorem push_top (m : Mem) (p link : Val) :
    (m.writeSize .q (p-8) link).readSize .q p = m.readSize .q p := by
  apply read_word_unchanged
  intro i hi
  apply writeN_outside
  intro j hj eq
  have sep : p + BitVec.ofNat 64 i ≠ p - 8 + BitVec.ofNat 64 j := by
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    intro same
    have conflict := congrArg (fun v => v - p) same
    dsimp only at conflict
    rw [BitVec.add_comm p,BitVec.add_sub_cancel,BitVec.add_comm p,BitVec.add_sub_cancel] at conflict
    have all : ∀ x y : Fin 8, BitVec.ofNat 64 x.val ≠ -8#64 + BitVec.ofNat 64 y.val := by decide +kernel
    exact all ⟨i,hi⟩ ⟨j,hj⟩ conflict
  exact sep eq

theorem stack_request {site : Site pc op} (h : ServiceLoans s u exports site.image) :
    request op (serviceState site.image exports u) = stackRequest op u := by
  obtain ⟨_,_,mem,regs,_⟩ := service_call site.member site.normal h
  cases op <;> simp only [stackRequest,request,regs,mem,BitVec.sub_add_cancel,push_top]

end Timer

end Discv5.ShellReceive.MacOS.X86_64
