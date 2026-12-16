import ImportedProofs.Discv5SendMessage.RISCV64ProbeRun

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
open Discv5.Bucket.RISCV64 (savedGpr OrdinaryWordWrite)

structure EncoderMap (code : Address → Prop) (linked : PacketEncode.RISCV64.LinkedImage) (p : Placement) (base : Address)
    (s : Machine) (e : PacketEncode.Layout) (f : PacketEncode.Frame)
    (input : PacketEncode.Input) (text : Address → Prop) : Prop where
  saved : ∀ i < 13, ∃ v, savedGpr s i = some v
  callerValid : (PacketEncode.RISCV64.callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(PacketEncode.RISCV64.callerCode base).Contains (link s)
  callerLoaded : ImageMapped (view p s) base (PacketEncode.RISCV64.image linked)
  profile : ∀ t, Bucket.RISCV64.Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Bucket.RISCV64.Stable p s t → ∀ a width, (width = 2 ∨ width = 4) → Span (PacketEncode.RISCV64.callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  stackWriteRam : ∀ t, Bucket.RISCV64.Stable p s t → ∀ addr, Span (PacketEncode.RISCV64.stack s) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  normal : ∀ addr, (PacketEncode.RISCV64.stack s).Contains addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr, Span (PacketEncode.RISCV64.stack s) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  loaded : ∀ q, (PacketEncode.RISCV64.callerCode base).Contains q → code q
  region : ∀ t, PacketEncode.RISCV64.Frame p s t → PacketEncode.RISCV64.RouteReady linked p t base (link s)
  host : (e.statusChoice input).status = 0 → PacketEncode.RISCV64.BodyHost linked p base (link s) e f input text
    (PacketEncode.RISCV64.checkedState linked p base e s input)
  cipher : (e.statusChoice input).status = 0 → PacketEncode.RISCV64.CipherHost linked p base e f text
    (PacketEncode.RISCV64.checkedState linked p base e s input)
  restore : (e.statusChoice input).status = 0 → ∀ t,
    PacketEncode.RISCV64.CipherState p text (PacketEncode.RISCV64.checkedState linked p base e s input) t →
    ∀ u, PacketEncode.RISCV64.Routing t u → PacketEncode.RISCV64.RestorePlatform linked p s u base
  rejection : ∀ u, PacketEncode.RISCV64.Routing (PacketEncode.RISCV64.initialArgs p base e s input) u →
    PacketEncode.RISCV64.RestorePlatform linked p s u base

theorem map_encoder {linked base} (v : l.Valid i) (sep : CodeSeparate l code)
    (a : l.isa = .riscv64) (ptr : stackPointer s = l.childSP)
    (pc : s.regs.get? .PC = some base) (reg : s.regs.get? .x2 = some l.childSP)
    (distinct : ∀ x y, (scope l code).protected x → privateArea l y → p.physical x = p.physical y → x = y)
    (g : EncoderMap code linked p base s (l.encoder (selected i) 0) l.frame
      (packet i (material i)) (encoderLoan l code)) :
    EncoderPlatform linked p base s (l.encoder (selected i) 0) l.frame
      (packet i (material i)) (encoderLoan l code) := by
  have fits : 2464 ≤ l.frame.depth := by
    simp [Layout.frame,PacketEncode.Frame.depth,a]
  have within : ∀ q, (PacketEncode.RISCV64.stack s).Contains q → l.stack.Contains q := by
    unfold PacketEncode.RISCV64.stack
    rw [ptr]
    exact (Layout.child_stack v fits).2
  have away : (PacketEncode.RISCV64.stack s).Disjoint (PacketEncode.RISCV64.callerCode base) :=
    fun q h loaded => sep q (g.loaded q loaded) (.inl (within q h))
  have lower : 2464 ≤ (stackPointer s).toNat := by
    rw [ptr]
    exact child_lower v fits
  have aligned : (stackPointer s).toNat % 16 = 0 := by
    have h := (Layout.frame_valid v).aligned
    unfold Layout.frame at h
    rw [a] at h
    rw [ptr]
    exact h
  have disjoint : ∀ x y, (PacketEncode.RISCV64.callerCode base).Contains x →
      (PacketEncode.RISCV64.stack s).Contains y → p.physical x ≠ p.physical y := by
    intro x y hx hy eq
    have e := distinct x y (.inl (g.loaded x hx)) (.inl (within y hy)) eq
    exact away y hy (e ▸ hx)
  have loan := encoder_delegation v code 0
  refine ⟨⟨pc,reg.trans (congrArg some ptr.symm),lower,aligned,g.saved,g.callerValid,g.alignment,
    g.outside,g.callerLoaded,g.profile,g.fetchRam,g.stackWriteRam,g.normal,g.contiguous,disjoint⟩,
    g.region,g.host,g.cipher,g.restore,?_,g.rejection⟩
  intro x hx y hy eq
  exact distinct x y (loan.read x hx) (loan.write y hy) (BitVec.eq_of_toNat_eq eq)

end Discv5.SendMessage.RISCV64
