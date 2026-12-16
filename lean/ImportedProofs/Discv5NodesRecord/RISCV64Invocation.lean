import ImportedProofs.Discv5NodesRecord.RISCV64Decision

namespace Discv5.NodesRecord.RISCV64
open Discv5.OnAddNode (RecordAt extent apart opposite word_at window_base Target observeBytes observe_succ word64)
open Discv5.OnAddNode (Decoded decoder_decision)
open Discv5.OnAddNode.RISCV64 (atBase)
open Discv5.OnAddNode.RISCV64 (Extends)
open Discv5.OnAddNode.RISCV64 (load64)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory)
open Discv5.ENRDecode.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

def writable (l : Layout) (a : Address) :=
  l.decoder.Contains a ∨ l.output.Contains a ∨ l.childStack.Contains a

def decoderRAM (l : Layout) (p : Placement) (addr : Address) :=
  ∃ a, writable l a ∧ addr = p.physical a

/-- Physical translation and grants for the actual child machine. The RAM
    image supplies the header, payload and scratch size. -/
structure DecoderView (l : Layout) (p : Placement) (linked : LinkedImage) (u : Machine) where
  layout : TranslatedMemory
  cpu : CPU
  /-- The logical register array uses a canonical slot for the hardwired zero register. -/
  zeroSlot : cpu.regs[0] = 0#64
  virtual : VirtualState layout u cpu
  back : ∀ a, l.record.Contains a ∨ writable l a → layout.observed a ∧ layout.backing a = p.physical a
  read : ∀ a, l.record.Contains a ∨ writable l a → cpu.mem.canRead a 1 = true
  write : ∀ a, writable l a ↔ cpu.mem.canWrite a 1 = true
  guard : GuardAccess linked cpu
  platform : DecoderPlatform layout (decoderRAM l p) u cpu
  outside : ¬layout.observed (cpu.reg 1)
  hosts : ∀ (input : Crypto.Reference.ByteList) (b : Buffers cpu input 10240),
    Loader (Lane.mk layout (decoderRAM l p) u cpu (fun _ => none) guard b platform)

variable {l : Layout} {desc : Descriptor l} {p : Placement} {base : Address} {s u : Machine} {linked : LinkedImage}

structure DecodeLoad (l : Layout) (p : Placement) (base : Address) (s : Machine)
    (linked : LinkedImage) where
  address : childPC base .decode = linkedAddress linked
  even : (sitePC base 60).toNat % 2 = 0
  recordApart : ∀ a, l.record.Contains a → ¬decoderRAM l p (p.physical a)
  ordinary : ∀ a, decoderRAM l p a → p.ordinary a
  mapped : ∀ t : Machine, Live p s t → Extends s t →
    (∀ addr : Address, (∀ a, l.workspace.Contains a → addr ≠ p.physical a) →
      (∀ a, (stack s).Contains a → addr ≠ p.physical a) → t.mem[addr.toNat]? = s.mem[addr.toNat]?) →
    t.regs.get? .PC = some (linkedAddress linked) → t.regs.get? .x1 = some (sitePC base 60) →
    t.regs.get? .x2 = some l.childSP → t.regs.get? .x10 = some l.record.base →
    t.regs.get? .x11 = some l.decoder.base → t.regs.get? .x12 = some l.output.base →
    DecoderView l p linked t

theorem DecodeSite.outside (site : DecodeSite desc p base s u) (v : l.Valid) (h : HeaderEntry l p s base)
    (addr : Address) (w : ∀ a, l.workspace.Contains a → addr ≠ p.physical a)
    (k : ∀ a, (stack s).Contains a → addr ≠ p.physical a) :
    u.mem[addr.toNat]? = s.mem[addr.toNat]? :=
  (site.frame addr (fun a hit => w a ((Layout.record_inside v).2 a hit))
    (fun a hit => w a ((Layout.decoder_inside v).2 a hit))).trans
    ((setup h.save).2.outside _ (fun ⟨a,hit,eq⟩ => k a hit eq))

theorem decoder_invocation (site : DecodeSite desc p base s u) (v : l.Valid) (h : HeaderEntry l p s base)
    (small : desc.wire.size ≤ 300) (loan : DecodeLoad l p base s linked) :
    ∃ x : Lane linked (recordList desc) 10240, Nonempty (Entry x) ∧ x.s.regs[0] = 0#64 ∧ x.start = u ∧ x.ram = decoderRAM l p ∧
      (∀ i, x.env i = none) ∧ x.s.reg 1 = sitePC base 60 ∧ x.s.reg 2 = l.childSP ∧
      x.s.reg 12 = l.output.base ∧
      (∀ a, writable l a → x.layout.observed a ∧ x.layout.backing a = p.physical a) ∧
      stackBuffer x.s = extent l.childStack ∧ scratchBuffer x.s 10240 = extent l.decoder ∧
      outputBuffer x.s = extent l.output := by
  let m := loan.mapped u site.live site.domain (site.outside v h) (by rw [site.pc,loan.address])
    site.ret site.sp site.input site.scratch site.output
  have b := decoder_buffers site v h.target small m.virtual
    (fun a hit => m.back a (hit.imp_right Or.inl)) m.read (fun a hit => (m.write a).mp hit) loan.even
  let x : Lane linked (recordList desc) 10240 :=
    ⟨m.layout,decoderRAM l p,u,m.cpu,fun _ => none,m.guard,b,m.platform⟩
  have ret : m.cpu.reg 1 = sitePC base 60 := by
    have r : (u.regs.get? .x1).map id = some (m.cpu.reg 1) := m.virtual.regs.gprs 1
    rw [Option.map_id,site.ret] at r
    exact Option.some.inj r.symm
  have sp : m.cpu.reg 2 = l.childSP := by
    have r : (u.regs.get? .x2).map id = some (m.cpu.reg 2) := m.virtual.regs.gprs 2
    rw [Option.map_id,site.sp] at r
    exact Option.some.inj r.symm
  have tmp : m.cpu.reg 11 = l.decoder.base := by
    have r : (u.regs.get? .x11).map id = some (m.cpu.reg 11) := m.virtual.regs.gprs 11
    rw [Option.map_id,site.scratch] at r
    exact Option.some.inj r.symm
  have out : m.cpu.reg 12 = l.output.base := by
    have r : (u.regs.get? .x12).map id = some (m.cpu.reg 12) := m.virtual.regs.gprs 12
    rw [Option.map_id,site.output] at r
    exact Option.some.inj r.symm
  have input : m.cpu.reg 10 = l.record.base := by
    have r : (u.regs.get? .x10).map id = some (m.cpu.reg 10) := m.virtual.regs.gprs 10
    rw [Option.map_id,site.input] at r
    exact Option.some.inj r.symm
  have stackEq : stackBuffer x.s = extent l.childStack := by
    change stackBuffer m.cpu = _
    rw [stackBuffer,sp,Layout.childStack,h.target]; rfl
  have tmpEq : scratchBuffer x.s 10240 = extent l.decoder := by
    change scratchBuffer m.cpu 10240 = _
    rw [scratchBuffer,tmp]; rfl
  have outEq : outputBuffer x.s = extent l.output := by
    change outputBuffer m.cpu = _
    rw [outputBuffer,out]; rfl
  refine ⟨x,⟨⟨m.hosts _ b,m.outside,?_,?_,?_,?_,?_⟩⟩,m.zeroSlot,rfl,rfl,fun _ => rfl,ret,sp,out,
    fun a hit => m.back a (.inr hit),stackEq,tmpEq,outEq⟩
  · intro a grant
    rw [stackEq,tmpEq,outEq]
    rcases (m.write a).mpr grant with sc | o | k
    · exact .inr (.inr sc)
    · exact .inr (.inl o)
    · exact .inl k
  · intro a hit
    rw [outEq] at hit
    exact (m.back a (.inr (.inr (.inl hit)))).1
  · intro a hit
    rw [tmpEq] at hit
    exact (m.back a (.inr (.inl hit))).1
  · intro a hit
    rw [stackEq] at hit
    exact (m.back a (.inr (.inr (.inr hit)))).1
  · intro a hit
    change (inputBuffer m.cpu (recordList desc)).Contains a at hit
    rw [inputBuffer,input] at hit
    exact (m.back a (.inl hit)).1

end Discv5.NodesRecord.RISCV64
