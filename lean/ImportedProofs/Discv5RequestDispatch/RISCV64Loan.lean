import ImportedProofs.Discv5RequestDispatch.Separate
import ImportedProofs.Discv5RequestDispatch.RISCV64Message

noncomputable section

namespace Discv5.RequestMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)

structure DispatchMapping (p : Placement) (s : Machine) (base : Address) (image : Address → Prop) : Prop where
  alignment : base.toNat % 4 = 0
  codeValid : ∀ r ∈ code base, r.Valid
  calleesBelow : 9424 ≤ base.toNat
  callerLoaded : Loaded p s base
  storeLoaded : StoreBE.RISCV64.CodeLoaded (storeLayout p) (storeTarget base) s
  uintLoaded : RLPUInt.RISCV64.CodeLoaded (storeLayout p) (uintTarget base) s
  finishLoaded : MsgFinish.RISCV64.Loaded p s (finishTarget base)
  headerLoaded : RLPHeader.RISCV64.CodeLoaded (storeLayout p) (MsgFinish.RISCV64.headerTarget (finishTarget base)) s
  copyLoaded : Copy.RISCV64.CodeLoaded (MsgFinish.RISCV64.layout p) (MsgFinish.RISCV64.copyTarget (finishTarget base)) s
  codeApart : (code base).Pairwise Region.Disjoint
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  linkApart : ¬inRegion (code base) (link s) ∧
    ∀ i < 4, ¬inRegion (owned s) (link s + BitVec.ofNat 64 i)
  platform : Boundary p s base
  text : ∀ r ∈ code base, ∀ q, r.Contains q → image q

end Discv5.RequestMessage.RISCV64

namespace Discv5.RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}

open RequestMessage.RISCV64
open Discv5.Bucket.RISCV64 (savedGpr)
open Discv5.LogDistance.RISCV64 (link)

structure MessageArgs (l : Layout) (j : Fin 32) (p : Placement) (base : Address) (s : Machine) : Prop where
  arch : l.isa = .riscv64
  sp : stackPointer s = l.sp
  work : scratch s = l.scratch.base
  slot : request s = (record l j.val).base
  pc : s.regs.get? .PC = some base
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  scratchReg : s.regs.get? .x10 = some (scratch s)
  requestReg : s.regs.get? .x11 = some (request s)
  scratchAligned : l.scratch.base.toNat % 8 = 0
  stateAligned : l.state.toNat % 8 = 0
  linkReg : s.regs.get? .x1 = some (link s)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  state : context p s = l.state
  count : (requestType p s ≠ 1#8 → distanceCount p s ≤ 3)

variable {j : Fin 32} {image : Address → Prop}

theorem message_data (input : Core (ramView p s) l i)
    (work : scratch s = l.scratch.base) (slot : request s = (record l j.val).base)
    (fit : (ramView p s).read8 ((record l j.val).base+125) ≠ 1#8 →
      ((ramView p s).read8 ((record l j.val).base+136)).toNat ≤ 3) :
    context p s = l.state ∧ (requestType p s ≠ 1#8 → distanceCount p s ≤ 3) := by
  unfold context requestType distanceCount
  rw [work,slot,← view_word]
  exact ⟨input.state,fit⟩

namespace MessageArgs
variable (h : MessageArgs l j p base s)
include h

theorem room : 112+112 ≤ l.depth := by
  rw [Layout.depth_exact,h.arch]
  decide

theorem input_shape :
    [requestLoan s,stateLoan s,sequenceLoan p s] = sources l j.val := by
  rw [requestLoan,stateLoan,sequenceLoan,h.slot,h.work,h.state]
  rfl

theorem output_shape :
    [stack s,nested s,temporary s,RequestMessage.RISCV64.output s] = outputs l 112 := by
  rw [stack,nested,temporary,source,RequestMessage.RISCV64.output,destination,h.work,h.sp]
  rfl

theorem aligned (g : Space l i image) : (stackPointer s).toNat % 16 = 0 := by
  rw [h.sp,g.valid.stackAlign,Layout.linkBytes,h.arch]
  rfl

theorem low (g : Space l i image) : 224 ≤ (stackPointer s).toNat := by
  rw [h.sp]
  exact h.room.trans g.valid.stackRoom

end MessageArgs

end Discv5.RequestDispatch.RISCV64
