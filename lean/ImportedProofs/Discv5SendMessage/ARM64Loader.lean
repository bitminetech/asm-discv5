import ImportedProofs.Discv5SendMessage.ARM64ProbeRun

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

structure EncoderMap (code : Address → Prop) (p : PacketEncode.ARM64.Children) (calls : PacketEncode.ARM64.CallWords)
    (s : State) (e : PacketEncode.Layout) (f : PacketEncode.Frame)
    (input : PacketEncode.Input) (text : Address → Prop) : Prop where
  linked : PacketEncode.ARM64.Relocations s.pc p calls
  image : PacketEncode.ARM64.ImageLoaded s.pc calls s.mem
  valid : (Region.mk s.pc 624).Valid
  stackWrite : s.mem.canWrite (Bucket.ARM64.stack s).base 96 = true
  loaded : ∀ q, (Region.mk s.pc 624).Contains q → code q
  host : (e.statusChoice input).status = 0 → PacketEncode.ARM64.HeaderHost s.pc p e f text
    (PacketEncode.ARM64.checkedState e s input)
  cipher : (e.statusChoice input).status = 0 → PacketEncode.ARM64.CipherHost p e f text
    (PacketEncode.ARM64.checkedState e s input)
  read : ∀ k < 12, s.mem.canRead (Bucket.ARM64.slot (PacketEncode.ARM64.privateSP s) k) 8 = true

theorem map_encoder {targets calls} (v : l.Valid i) (sep : CodeSeparate l code)
    (a : l.isa = .arm64) (ptr : s.sp = l.childSP)
    (running : s.status = .Running)
    (g : EncoderMap code targets calls s (l.encoder (selected i) 0) l.frame
      (packet i (material i)) (encoderLoan l code)) :
    EncoderPlatform targets calls s (l.encoder (selected i) 0) l.frame
      (packet i (material i)) (encoderLoan l code) := by
  have fits : 96 ≤ l.frame.depth := by
    simp [Layout.frame,PacketEncode.Frame.depth,a]
  have within : ∀ q, (Bucket.ARM64.stack s).Contains q → l.stack.Contains q := by
    unfold Bucket.ARM64.stack
    rw [ptr]
    exact (Layout.child_stack v fits).2
  have away : (Bucket.ARM64.stack s).Disjoint (Region.mk s.pc 624) :=
    fun q h loaded => sep q (g.loaded q loaded) (.inl (within q h))
  have lower : 96 ≤ (s.sp).toNat := by
    rw [ptr]
    exact child_lower v fits
  have aligned : (s.sp).toNat % 16 = 0 := by
    have h := (Layout.frame_valid v).aligned
    unfold Layout.frame at h
    rw [a] at h
    rw [ptr]
    exact h
  exact ⟨⟨running,g.linked,g.image,g.valid,lower,aligned,g.stackWrite,away⟩,g.host,g.cipher,g.read⟩

end Discv5.SendMessage.ARM64
