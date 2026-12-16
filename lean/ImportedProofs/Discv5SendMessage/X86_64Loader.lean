import ImportedProofs.Discv5SendMessage.X86_64ProbeRun

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

structure EncoderMap (code : Address → Prop) (p : PacketEncode.X86_64.Children) (calls : PacketEncode.X86_64.CallWords)
    (g : Copy.X86_64.Grants) (auth : Crypto.Baseline.Authority)
    (s : Cpu) (e : PacketEncode.Layout) (f : PacketEncode.Frame)
    (input : PacketEncode.Input) (text : Address → Prop) : Prop where
  linked : PacketEncode.X86_64.Relocations s.rip p calls
  image : PacketEncode.X86_64.ImageLoaded s.rip calls s.mem
  valid : (Region.mk s.rip PacketEncode.X86_64.extent).Valid
  loaded : ∀ q, (Region.mk s.rip PacketEncode.X86_64.extent).Contains q → code q
  host : (e.statusChoice input).status = 0 → PacketEncode.X86_64.HeaderHost s.rip p g e f text
    (PacketEncode.X86_64.checkedState e s input)
  cipher : (e.statusChoice input).status = 0 → PacketEncode.X86_64.CipherHost p auth e f text
    (PacketEncode.X86_64.checkedState e s input)

theorem map_encoder {targets calls copies auth} (v : l.Valid i) (sep : CodeSeparate l code)
    (a : l.isa = .x86_64) (ptr : s.regs.rsp = l.childSP)
    (running : s.ms = none) (ret : canonical (continuation s) = true)
    (g : EncoderMap code targets calls copies auth s (l.encoder (selected i) 0) l.frame
      (packet i (material i)) (encoderLoan l code)) :
    EncoderPlatform targets calls copies auth s (l.encoder (selected i) 0) l.frame
      (packet i (material i)) (encoderLoan l code) := by
  have fits : 2424 ≤ l.frame.depth := by
    simp [Layout.frame,PacketEncode.Frame.depth,a]
  have within : ∀ q, (PacketEncode.X86_64.stack s).Contains q → l.stack.Contains q := by
    unfold PacketEncode.X86_64.stack
    rw [ptr]
    exact (Layout.child_stack v fits).2
  have away : (PacketEncode.X86_64.stack s).Disjoint (Region.mk s.rip PacketEncode.X86_64.extent) :=
    fun q h loaded => sep q (g.loaded q loaded) (.inl (within q h))
  have lower : 2424 ≤ (s.regs.rsp).toNat := by
    rw [ptr]
    exact child_lower v fits
  exact ⟨⟨running,g.linked,g.image,g.valid,lower,away⟩,g.host,g.cipher,ret⟩

end Discv5.SendMessage.X86_64
