import ImportedProofs.Discv5OnHandshake.RISCV64RecordBuffers

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory)
open Discv5.ENRDecode.RISCV64
open Crypto.RISCV64 (CPU)

open SendMessage (Layout)
open OnMessagePacket (childArea callSP)
open PacketEncode.RISCV64 (ramView)
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {base : Word} {l : Layout} {msg : SendMessage.Input} {q : Pointers}
  {i : Input} {u : Machine} {p : Placement} {layout : TranslatedMemory} {cpu : CPU} {linked : LinkedImage}

def writable (l : Layout) (a : Address) :=
  (arena l).Contains a ∨ (publication l).Contains a ∨ (childArea (callSP l) 2064).Contains a

def decoderRAM (l : Layout) (p : Placement) (addr : Address) :=
  ∃ a, writable l a ∧ addr = p.physical a

/-- Physical translation and grants for the actual child machine. The header,
    payload and scratch size are read back from RAM. -/
structure RecordHost (l : Layout) (p : Placement) (linked : LinkedImage) (u : Machine) where
  layout : TranslatedMemory
  cpu : CPU
  /-- The logical register array uses a canonical slot for the hardwired zero register. -/
  zeroSlot : cpu.regs[0] = 0#64
  virtual : VirtualState layout u cpu
  back : ∀ a, (embedded l).Contains a ∨ writable l a → layout.observed a ∧ layout.backing a = p.physical a
  read : ∀ a, (embedded l).Contains a ∨ writable l a → cpu.mem.canRead a 1 = true
  write : ∀ a, writable l a ↔ cpu.mem.canWrite a 1 = true
  guard : GuardAccess linked cpu
  platform : DecoderPlatform layout (decoderRAM l p) u cpu
  outside : ¬layout.observed (cpu.reg 1)
  hosts : ∀ (input : Crypto.Reference.ByteList) (b : Buffers cpu input 10240),
    Loader (Lane.mk layout (decoderRAM l p) u cpu (fun _ => none) guard b platform)

theorem record_invocation (site : AtChild base l q .decode u) (v : l.Valid msg)
    (work : q.work = l.scratch.base) (dec : Decoded i)
    (rawAt : EmbeddedAt l i (ramView p u))
    (header : (ramView p u).read64 (arena l).base = 10240)
    (m : RecordHost l p linked u)
    (even : (sitePC base (resumeSite .decode)).toNat % 2 = 0) :
    ∃ x : Lane linked (recordList i) 10240, Nonempty (Entry x) ∧ x.s.regs[0] = 0#64 ∧ x.start = u ∧ x.ram = decoderRAM l p ∧
      (∀ i, x.env i = none) ∧ x.s.reg 1 = sitePC base (resumeSite .decode) ∧ x.s.reg 2 = (callSP l) ∧
      x.s.reg 12 = (publication l).base ∧
      (∀ a, writable l a → x.layout.observed a ∧ x.layout.backing a = p.physical a) ∧
      stackBuffer x.s = (childArea (callSP l) 2064) ∧ scratchBuffer x.s 10240 = (arena l) ∧
      outputBuffer x.s = (publication l) := by
  obtain ⟨arg1,arg2,arg3⟩ := record_args site work
  have b := decoder_buffers site v work dec rawAt header m.virtual
    (fun a hit => m.back a (hit.imp_right Or.inl)) m.read (fun a hit => (m.write a).mp hit) even
  let x : Lane linked (recordList i) 10240 :=
    ⟨m.layout,decoderRAM l p,u,m.cpu,fun _ => none,m.guard,b,m.platform⟩
  have ret : m.cpu.reg 1 = sitePC base (resumeSite .decode) := by
    have r : (u.regs.get? .x1).map id = some (m.cpu.reg 1) := m.virtual.regs.gprs 1
    rw [Option.map_id,site.link] at r
    exact Option.some.inj r.symm
  have sp : m.cpu.reg 2 = (callSP l) := by
    have r : (u.regs.get? .x2).map id = some (m.cpu.reg 2) := m.virtual.regs.gprs 2
    rw [Option.map_id,site.sp] at r
    exact Option.some.inj r.symm
  have tmp : m.cpu.reg 11 = (arena l).base := by
    have r : (u.regs.get? .x11).map id = some (m.cpu.reg 11) := m.virtual.regs.gprs 11
    rw [Option.map_id,arg2] at r
    exact Option.some.inj r.symm
  have out : m.cpu.reg 12 = (publication l).base := by
    have r : (u.regs.get? .x12).map id = some (m.cpu.reg 12) := m.virtual.regs.gprs 12
    rw [Option.map_id,arg3] at r
    exact Option.some.inj r.symm
  have input : m.cpu.reg 10 = (embedded l).base := by
    have r : (u.regs.get? .x10).map id = some (m.cpu.reg 10) := m.virtual.regs.gprs 10
    rw [Option.map_id,arg1] at r
    exact Option.some.inj r.symm
  have stackEq : stackBuffer x.s = (childArea (callSP l) 2064) := by
    change stackBuffer m.cpu = _
    rw [stackBuffer,sp]; rfl
  have tmpEq : scratchBuffer x.s 10240 = (arena l) := by
    change scratchBuffer m.cpu 10240 = _
    rw [scratchBuffer,tmp]; rfl
  have outEq : outputBuffer x.s = (publication l) := by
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
    change (inputBuffer m.cpu (recordList i)).Contains a at hit
    rw [inputBuffer,input] at hit
    exact (m.back a (.inl hit)).1

end Discv5.OnHandshake.RISCV64
