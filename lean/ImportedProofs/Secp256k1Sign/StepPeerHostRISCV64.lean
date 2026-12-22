import ImportedProofs.Secp256k1Sign.StepPeerData
import ImportedProofs.Secp256k1Sign.StepPacketResumeRISCV64
import Equal.Discv5OnAddNodeRISCV64
import Proofs.Discv5NodeFindRISCV64Loans

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (stack stackPointer)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState readView readView_bytes)
open Crypto.RISCV64.SailPort (readValue_eight)

set_option maxRecDepth 48000
set_option maxHeartbeats 4900000

/-- Host mappings and frame resources for the node admission handler. -/
structure StepHost (l : Layout) (p : Placement) (base : Address) (s : Machine) (linked : LinkedImage) where
  valid : l.Valid
  save : SaveEntry p s base
  target : l.target = .riscv64
  sp : stackPointer s = l.sp
  distinct : DistinctSlots p s
  eventApart : ∀ a b, l.event.Contains a → (stack s).Contains b → p.physical a ≠ p.physical b
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  user : s.regs.get? .cur_privilege = some .User
  profile : ∀ t, Live p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Live p s t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  readAddress : ∀ t, Live p s t → ∀ addr, (stack s).Contains addr ∨ l.event.Contains addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run t = .ok (.Virtaddr addr) t
  dataProfile : ∀ t, Live p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run t = .ok mode t
  readRam : ∀ t, Live p s t → ∀ a, Span (stack s) a 8 ∨ Span l.event a 8 → a.toNat % 8 = 0 →
    ReadAt (view p t) t a (p.physical a) 8 (.Load .Data)
  contiguous : ∀ off, off+8 ≤ 24 → off%8 = 0 → Contiguous p (slot l off)
  write : ∀ t, Live p s t → ∀ off, off+8 ≤ 24 → off%8 = 0 →
    OrdinaryWordWrite t (slot l off) (p.physical (slot l off))
  copy : CopyLoad l p s base
  scratch : ScratchLoan l p s base
  decoder : DecodeLoad l p base s linked
  node : NodeLoad l p s base
  returnSite : ReturnLoad l p base s
  stateSeparate : ∀ a, l.stateRegion.Contains a → ∀ b, l.workspace.Contains b ∨ l.stack.Contains b →
    p.physical a ≠ p.physical b
  stateUnique : ∀ a b, l.stateRegion.Contains a → l.stateRegion.Contains b → p.physical a = p.physical b → a = b

variable {l : Layout} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage}
variable {buf : OnDatagram.Buffers} {size : Nat} {linkMode : Step.RISCV64.LinkLayout}
  {origin : Address}

def StepHost.entry (h : StepHost l p base s linked)
    {layout : TranslatedMemory} {cpu : CPU}
    (mapped : VirtualState layout s cpu)
    (lengthBytes : ∀ j < 8, let q := l.event.base+16+BitVec.ofNat 64 j
      layout.observed q ∧ p.physical q = layout.backing q)
    (payload : ∀ j < l.wire.size, let q := l.payload.base+BitVec.ofNat 64 j
      layout.observed q ∧ p.physical q = layout.backing q)
    (entered : Step.RISCV64.Entered linkMode origin buf (.addNode l.wire) size cpu)
    (scratch : buf.scratch = l.workspace.base) (ptr : buf.event = l.event.base) :
    Entry l p base s linked := by
  obtain ⟨event,_,len,data⟩ := entered.data.peer_data ptr
  have work := entered.work.trans scratch
  have shared (q : Address) (ok : layout.observed q ∧ p.physical q = layout.backing q) :
      (view p s).byteAt q = cpu.mem.read8 q := by
    change (s.mem[(p.physical q).toNat]?).getD 0 = _
    rw [ok.2]
    exact mapped.ram q ok.1
  have word := NodeFind.RISCV64.mappedBytes_equal (view p s)
    (readView cpu.mem layout.observed layout.observed) (l.event.base+16) 8
    (fun j hj => shared _ (lengthBytes j hj))
  rw [readView_bytes,readValue_eight] at word
  have len := word.trans len
  have same : observeBytes (view p s).byteAt l.payload.base l.wire.size =
      observeBytes cpu.mem.read8 l.payload.base l.wire.size := by
    apply List.map_congr_left
    intro j hj
    exact shared _ (payload j (List.mem_range.mp hj))
  have data : EventBytes l (view p s).byteAt := same.trans data
  have x := mapped.regs.gprs 10
  have y := mapped.regs.gprs 11
  change (s.regs.get? .x10).map id = _ at x
  change (s.regs.get? .x11).map id = _ at y
  rw [Option.map_id,work] at x
  rw [Option.map_id,event] at y
  have work := x
  have event := y
  exact ⟨h.valid,
    ⟨h.save, h.target, h.sp, work, event, len, h.distinct, h.eventApart, h.linkReg, h.linkAligned, h.user, h.profile, h.fetchRam, h.readAddress, h.dataProfile, h.readRam⟩,
    data,
    h.contiguous,
    h.write,
    h.copy,
    h.scratch,
    h.decoder,
    h.node,
    h.returnSite,
    h.stateSeparate,
    h.stateUnique⟩

end Discv5.OnAddNode.RISCV64
