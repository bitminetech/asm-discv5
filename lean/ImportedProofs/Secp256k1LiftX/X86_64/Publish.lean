import ImportedProofs.Secp256k1LiftX.X86_64.SelectY
import ImportedProofs.Secp256k1LiftX.X86_64.PublishAccess
import ImportedProofs.Secp256k1LiftX.X86_64.BodyReturn

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority)

private theorem keep_written_word {s : Cpu} {a : Authority} (h : Invocation s a)
    (off : Nat) (fit : off + 32 ≤ 96) (m : Mem) (word : Nat → Val) (p : Val)
    (away : ¬(regionSlice (outputRegion s) off 32).Contains p) :
    (writes m (s.regs.get .rdi + BitVec.ofNat 64 off) word 4).read p = m.read p := by
  have distance := caller_outside_delta (regionSlice (outputRegion s) off 32)
    (regionSlice_valid (outputRegion s) off 32 h.outputRead.extent fit) p away
  change 32 ≤ (p - (s.regs.get .rdi + BitVec.ofNat 64 off)).toNat at distance
  rw [← byteView_read, ← byteView_read m, writes_byteView]
  unfold Arm64.Memory.read8
  rw [writeWords_outside _ _ _ 4 p distance]

private theorem copy_readback (m n : Mem) (src dst : Val) (off : Nat) :
    readLimbs (writes n dst (fun i => m.readSize .q (src + BitVec.ofNat 64 (off + 8*i))) 4) dst =
      readLimbs m (src + BitVec.ofNat 64 off) := by
  have agree : writes n dst (fun i => m.readSize .q (src + BitVec.ofNat 64 (off + 8*i))) 4 =
      writes n dst (Crypto.Kzg.FrMul.X86_64.outputWord (readLimbs m (src + BitVec.ofNat 64 off))) 4 := by
    apply writes_congr
    intro i inside
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> unfold readLimbs Crypto.Kzg.FrMul.X86_64.outputWord <;>
      simp only [Nat.reduceMul, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_zero]
  rw [agree]
  exact limbs_at_writes (writes_byteView _ _ _ _)

structure OutputReady (s before decoded selected t : Cpu) (a : Authority) : Prop where
  pc : t.rip = s.rip + 0x234#64
  context : BodyContext s t
  status : t.regs.get .rax = 0
  x : (readLimbs t.mem (s.regs.get .rdi)).value = encodeMont prime (coordinate s).value
  y : (readLimbs t.mem (s.regs.get .rdi + 32#64)).value = selectedY s
  z : (readLimbs t.mem (s.regs.get .rdi + 64#64)).value = encodeMont prime 1
  frame : ∀ p, ¬(workingStack s).Contains p → ¬(outputRegion s).Contains p →
    t.mem.read p = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).read p
  trace : ∃ c : SquarePower s a,
    LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s
      (selectedTrace c before decoded ++ parentTrace publish selected) t ∧ SelectedY s before decoded selected a

attribute [local irreducible] readLimbs

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
theorem Invocation.publish_point {s before decoded t : Cpu} {a : Authority} (h : Invocation s a)
    (selected : SelectedY s before decoded t a) : OutputReady s before decoded t (execute publish t) a := by
  let u := execute publish t
  have published := publish_effect t selected.context.live (h.publish_separation selected.context)
  obtain ⟨c, past, _, _⟩ := selected.trace
  have replay := h.restrict.run_local_exact past wrapper_checks.2.2.2.2.2.2.2.2.1 selected.pc
    (h.restrict.publish_data selected.context) published.live
  have ctx : BodyContext s u := ⟨published.live, (published.registers _ (by decide)).trans selected.context.stack,
    (published.registers _ (by decide)).trans selected.context.output,
    (published.registers _ (by decide)).trans selected.context.input,
    (published.registers _ (by decide)).trans selected.context.table⟩
  let fY := fun i => t.mem.readSize .q (t.regs.get .rsp + BitVec.ofNat 64 (64 + 8*i))
  let fZ := fun i => t.mem.readSize .q (t.regs.get .r15 + BitVec.ofNat 64 (40 + 8*i))
  let mid := writes t.mem (s.regs.get .rdi + 32#64) fY 4
  have final : u.mem = writes mid (s.regs.get .rdi + 64#64) fZ 4 := by
    rw [published.memory, publishedMemory, publishedY, selected.context.output]
  have noWrite (off : Nat) (fit : off + 32 ≤ 96) (p : Val) (outside : ¬(outputRegion s).Contains p) :
      ¬(regionSlice (outputRegion s) off 32).Contains p :=
    fun hit => outside (regionSlice_inside (outputRegion s) off 32 h.outputRead.extent fit p hit)
  have avoid (off : Nat) (left : off + 32 ≤ 64) (p : Val)
      (hit : (regionSlice (outputRegion s) off 32).Contains p) :
      ¬(regionSlice (outputRegion s) 64 32).Contains p :=
    fun other => regionSlices_disjoint (outputRegion s) off 32 64 32 h.outputRead.extent
      left (by change 96 ≤ 96; decide) p ⟨hit, other⟩
  refine ⟨?_, ctx, published.status, ?_, ?_, ?_, ?_, c, replay, selected⟩
  · rw [published.pc, selected.pc, BitVec.add_assoc]
    rfl
  · let x := regionSlice (outputRegion s) 0 32
    have keep := limbs_preserved (m := u.mem) (n := t.mem) x
      (regionSlice_valid (outputRegion s) 0 32 h.outputRead.extent (by change 32 ≤ 96; decide))
      (by change 32 ≤ 32; decide) (fun p hit => by
        have away32 : ¬(regionSlice (outputRegion s) 32 32).Contains p := fun other =>
          regionSlices_disjoint (outputRegion s) 0 32 32 32 h.outputRead.extent
            (by decide) (by change 64 ≤ 96; decide) p ⟨hit, other⟩
        have away64 : ¬(regionSlice (outputRegion s) 64 32).Contains p := fun other =>
          regionSlices_disjoint (outputRegion s) 0 32 64 32 h.outputRead.extent
            (by decide) (by change 96 ≤ 96; decide) p ⟨hit, other⟩
        rw [final]
        exact (keep_written_word h 64 (by decide) mid fZ p away64).trans
          (keep_written_word h 32 (by decide) t.mem fY p away32))
    have address : x.base = s.regs.get .rdi := BitVec.add_zero _
    rw [address] at keep
    rw [keep, selected.x]
  · let y := regionSlice (outputRegion s) 32 32
    have keep := limbs_preserved (m := u.mem) (n := mid) y
      (regionSlice_valid (outputRegion s) 32 32 h.outputRead.extent (by change 64 ≤ 96; decide))
      (by change 32 ≤ 32; decide) (fun p hit => by
        rw [final]
        exact keep_written_word h 64 (by decide) mid fZ p (avoid 32 (by decide) p hit))
    change (readLimbs u.mem y.base).value = _
    rw [keep]
    have copied := copy_readback t.mem t.mem (t.regs.get .rsp) (s.regs.get .rdi + 32#64) 64
    change readLimbs mid y.base = _ at copied
    rw [copied, ← slot_read]
    exact selected.root
  · have copied := copy_readback t.mem mid (t.regs.get .r15) (s.regs.get .rdi + 64#64) 40
    rw [final, copied, selected.context.table]
    have address : (constantsRegion s).base + 40#64 = s.rip + 0x1380#64 := by
      change s.rip + 0x1358#64 + 40#64 = _
      bv_omega
    rw [address, h.image_limbs past (off := 0x1380) (by decide), ← address]
    exact h.montOne
  · intro p work output
    rw [final]
    exact (keep_written_word h 64 (by decide) mid fZ p (noWrite 64 (by decide) p output)).trans
      ((keep_written_word h 32 (by decide) t.mem fY p (noWrite 32 (by decide) p output)).trans
        (selected.frame p work (fun hit => output (regionSlice_inside (outputRegion s) 0 32
          h.outputRead.extent (by change 32 ≤ 96; decide) p hit))))

end Discv5.Imported.Secp256k1LiftX.X86_64
