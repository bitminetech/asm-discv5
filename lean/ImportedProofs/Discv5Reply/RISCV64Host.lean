import ImportedProofs.Discv5Reply.RISCV64Second

noncomputable section

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.RISCV64 (stack pushState OrdinaryWordWrite Access)
open Discv5.Bucket.RISCV64 (Stable)

/-- Placement, grants and scheduler for the second call. Argument values,
    callee stack bounds and the input descriptor are supplied by Reply. -/
structure ReplyHost (v : l.Valid i) (c : Context p l i code) (initial : Machine) : Prop where
  callerValid : (callerCode c.base).Valid
  alignment : c.base.toNat % 4 = 0
  outside : ¬(callerCode c.base).Contains (link initial)
  callerLoaded : ImageMapped (view p initial) c.base linkedBytes
  mode : ∀ t, Stable p initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Stable p initial t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode c.base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  stackWriteRam : ∀ t, Stable p initial t → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  normal : ∀ addr, (stack initial).Contains addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr, Span (stack initial) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  disjoint : ∀ a b, (callerCode c.base).Contains a → (stack initial).Contains b → p.physical a ≠ p.physical b
  distinct : ∀ u b, (scope l code).protected u → (stack initial).Contains b →
      p.physical u = p.physical b → u = b
  map : Mapping p (scope l code).protected (l.header.base+32)
  access : let u := pushState p initial c.base 13
      ∀ t, Kept u t → t.mem = u.mem → Ready p t c.base (link initial) ∧ WordRead p t (l.scratch.base+8)
  store : let u := contextState (pushState p initial c.base 13) c.base l.scratch.base l.target.base l.endpoint.base l.state
      ∀ t, Kept u t → t.mem = u.mem → Ready p t c.base (link initial) ∧
        OrdinaryWordWrite t (l.header.base+32) (p.physical (l.header.base+32))
  image : ∀ q, (callerCode c.base).Contains q → code q
  unique : UniqueData p l code
  align : ∀ child, Sail.BitVec.access (childPC c.base child) 0 = 0#1
  even : ∀ n, (sitePC c.base n).toNat % 2 = 0
  profile : ∀ s, Reach c initial s → ∀ t, Kept s t → t.mem = s.mem →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t ∧
    ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode c.base) a width →
      OrdinaryRead (view p t) t a width (.InstructionFetch ())
  prepare : MaterialGrants c initial
  encoder : EncoderGrants c initial
  queue : QueueGrants c initial
  restore : ∀ {s}, AtReturn c initial s →
    ExitPlatform p initial (returnPtr s c.base l.header.base) c.base
  rights : Rights l (callerCode c.base).Contains p.readable p.writable p.executable
  ordinary : ∀ a, (scope l code).protected a → p.ordinary (p.physical a)
  schedule : ∃ outer : Nat → Option (Peer p (scope l code)),
    ∀ n, c.peer n = (outer n).map (delegate (encoder_delegation v code 0))

end Discv5.SendMessage.RISCV64

namespace Discv5.Reply.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

theorem establish {c : SendMessage.RISCV64.Context p l i (loan l code)} {dest ret : Address} {n mid : Arm64.Memory}
    (g : Space l i r code) (a : l.isa = .riscv64)
    (basePC : c.base = dest) (stop : c.stop = ret)
    (u : Parameters l dest ret s) (input : Before n l i)
    (kept : Retained l code i n mid (ramView p s))
    (m : SendMessage.RISCV64.ReplyHost g.valid c s) :
    SendMessage.RISCV64.Interface c s := by
  obtain ⟨data,size,offset⟩ := kept.stable.ready g.valid input kept.message
  have pc := u.pc.trans (congrArg some basePC.symm)
  have top : stackPointer s = l.sp := by unfold stackPointer; rw [u.sp]; rfl
  have stack : s.regs.get? .x2 = some (stackPointer s) := u.sp.trans (congrArg some top.symm)
  have room : 112 ≤ l.depth := by rw [Layout.depth_exact,a]; decide
  have low : 112 ≤ (stackPointer s).toNat := top.symm ▸ room.trans g.valid.stackRoom
  have aligned : (stackPointer s).toNat % 16 = 0 := by
    rw [top,g.valid.stackAlign,Layout.linkBytes,a]
    rfl
  have entry : SendMessage.RISCV64.SaveEntry p s c.base :=
    ⟨pc,stack,low,aligned,u.saved,m.callerValid,m.alignment,m.outside,m.callerLoaded,
      m.mode,m.fetchRam,m.stackWriteRam,m.normal,m.contiguous,m.disjoint⟩
  have origin : SendMessage.RISCV64.Origin c s :=
    ⟨stop.trans u.link.symm,entry,g.valid,a,top.symm,g.separate,
      data,u.work,u.peer,u.ep,m.distinct,m.map,m.access,m.store,m.image,m.unique,m.align,m.even,m.profile,input.udp⟩
  exact ⟨⟨origin,m.prepare,m.encoder,m.queue,m.restore⟩,size,offset,m.rights,m.ordinary,m.schedule⟩

end Discv5.Reply.RISCV64
