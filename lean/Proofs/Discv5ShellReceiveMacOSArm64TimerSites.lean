import Proofs.Discv5ShellReceiveMacOSArm64Service

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOS.Imports (armImages)

namespace Service

def disableAcquire : Site 43 (.common .cancellationState) :=
  ⟨armImages[2],List.getElem_mem (by decide : 2 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

def openQueue : Site 44 (.common .openQueue) :=
  ⟨armImages[3],List.getElem_mem (by decide : 3 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

def thread : Site 47 (.common .currentThread) :=
  ⟨armImages[4],List.getElem_mem (by decide : 4 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

def enableTimer : Site 59 (.common .cancellationState) :=
  ⟨armImages[5],List.getElem_mem (by decide : 5 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

def installTimer : Site 77 (.common .armQueue) :=
  ⟨armImages[6],List.getElem_mem (by decide : 6 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

def pairPoll : Site 90 (.common .poll) :=
  ⟨armImages[7],List.getElem_mem (by decide : 7 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

def disableAllocate : Site 99 (.common .cancellationState) :=
  ⟨armImages[8],List.getElem_mem (by decide : 8 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

def allocate : Site 107 (.common .allocateSet) :=
  ⟨armImages[9],List.getElem_mem (by decide : 9 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

def enableSelect : Site 125 (.common .cancellationState) :=
  ⟨armImages[10],List.getElem_mem (by decide : 10 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

def selectWait : Site 131 (.common .select) :=
  ⟨armImages[11],List.getElem_mem (by decide : 11 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

def allocationErrno : Site 140 (.common .errnoPointer) :=
  ⟨armImages[12],List.getElem_mem (by decide : 12 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

def timerErrno : Site 144 (.common .errnoPointer) :=
  ⟨armImages[13],List.getElem_mem (by decide : 13 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

def disableRelease : Site 149 (.common .cancellationState) :=
  ⟨armImages[14],List.getElem_mem (by decide : 14 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

def restore : Site 157 (.common .cancellationState) :=
  ⟨armImages[15],List.getElem_mem (by decide : 15 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

def openErrno : Site 162 (.common .errnoPointer) :=
  ⟨armImages[16],List.getElem_mem (by decide : 16 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

variable {s t : State} {slot : Nat} {base : Address} {reply : ServiceReturn}

theorem Post.args (h : Post base slot s t reply) : Kept s t :=
  ⟨h.kept 19 (by decide) (by decide),h.kept 20 (by decide) (by decide),
    h.kept 21 (by decide) (by decide)⟩

theorem Post.ready (h : Post base slot s t reply) :
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) := h.kept 22 (by decide) (by decide)

theorem Post.error (h : Post base slot s t reply) :
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := h.kept 23 (by decide) (by decide)

theorem Post.tick (h : Post base slot s t reply) :
    t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := h.kept 24 (by decide) (by decide)

end Service

end Discv5.ShellReceive.MacOS.ARM64
