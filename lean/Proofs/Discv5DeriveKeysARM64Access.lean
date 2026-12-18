import Proofs.Discv5DeriveKeysARM64Resume

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (caller_region_read caller_region_write runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Discv5.Imported.Secp256k1PointMul.ARM64 (linked_readable)

variable {s t : State} {layout : LinkLayout}

theorem linked_forward {ι : Type} {images : ι → Arm64.Program} {events}
    (run : LinkedExecution images s events t) : Forward s.mem t.mem :=
  ⟨run.keeps_permissions, linked_readable run⟩

theorem Layout.alignedFrame (h : Layout s) (n : Nat) (fit : n ≤ 2160) (multiple : n % 16 = 0) :
    (s.sp - BitVec.ofNat 64 n) &&& 15#64 = 0#64 := by
  apply mask_aligned
  have room := h.room
  have aligned := h.aligned
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega)]
  omega

theorem Grants.writeFrame (g : Grants layout s) (off : Nat) (fit : off + 8 ≤ 848) :
    s.mem.canWrite (frameSP s + BitVec.ofNat 64 off) 8 = true := by
  have grant := caller_region_write s.mem (stack s) g.stackWrite.valid g.stackWrite.writes
    (1312 + off) 8 (by change 1312 + off + 8 ≤ 2160; omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc,
    show (stack s).base + BitVec.ofNat 64 1312 = frameSP s by change frameSP s - 1312#64 + 1312#64 = _; bv_omega] at grant
  exact grant

theorem Grants.enter (g : Grants layout s) (h : Layout s) : Entered s (runDecoded entryCode s) := by
  have kept : Forward s.mem (frameMem s 96#64) :=
    Forward.words s.mem (s.sp - 96#64) (fun i => s.readReg64 (savedRegister i)) 12
  apply entry_effect
  · exact beq_iff_eq.mpr (mask_aligned _ h.aligned)
  · exact h.alignedFrame 96 (by decide) (by decide)
  · intro i
    have slot := g.writeFrame (752 + 8 * i.val) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc,
      show frameSP s + BitVec.ofNat 64 752 = s.sp - 96#64 by unfold frameSP; bv_omega] at slot
    exact slot
  · exact h.alignedFrame 848 (by decide) (by decide)
  · rw [kept.write]
    simpa using g.writeFrame 0 (by decide)
  · rw [kept.write]; exact g.writeFrame 8 (by decide)
  · rw [kept.write]; exact g.writeFrame 16 (by decide)

theorem Grants.exit (g : Grants layout s) (h : Layout s) (frame : t.sp = frameSP s)
    (kept : Forward s.mem t.mem) : ExitAccess t := by
  constructor
  · rw [frame, show frameSP s + 752#64 = s.sp - 96#64 by unfold frameSP; bv_omega]
    exact h.alignedFrame 96 (by decide) (by decide)
  · intro i
    apply kept.read
    have grant := caller_region_read s.mem (stack s) h.valid g.stackWrite.bytes
      (2064 + 8 * i.val) 8 (by change 2064 + 8 * i.val + 8 ≤ 2160; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc,
      show (stack s).base + BitVec.ofNat 64 2064 = t.sp + 752#64 by
        rw [frame]; change frameSP s - 1312#64 + 2064#64 = _; bv_omega] at grant
    exact grant

theorem Grants.prepare (g : Grants layout s) (h : Layout s) (frame : t.sp = frameSP s)
    (kept : Forward s.mem t.mem) (b : Setup) : Prepared b t (b.prepare t) := by
  apply b.effect
  · rw [frame]; exact h.alignedFrame 848 (by decide) (by decide)
  · cases b <;> simp only [Setup.writable, kept.write, frame]
    all_goals repeat' apply And.intro
    · exact g.writeFrame 80 (by decide)
    · exact g.writeFrame 64 (by decide)
    · exact g.writeFrame 72 (by decide)
    · exact g.writeFrame 152 (by decide)
    · exact g.writeFrame 304 (by decide)
    · exact g.writeFrame 288 (by decide)
    · exact g.writeFrame 296 (by decide)
    · exact g.writeFrame 360 (by decide)
    · exact g.writeFrame 344 (by decide)
    · exact g.writeFrame 352 (by decide)
    · exact g.writeFrame 464 (by decide)
    · exact g.writeFrame 472 (by decide)
    · exact g.writeFrame 712 (by decide)
    · exact g.writeFrame 696 (by decide)
    · exact g.writeFrame 704 (by decide)

theorem Entered.progress {u : State} {events} (e : Entered s u)
    (call : Discv5.Imported.Secp256k1ECDH.ARM64.Call (ecdhEntry layout s u) t events (inputs s)) :
    Forward s.mem t.mem := (e.forward layout).trans (linked_forward call.run)

end Discv5.DeriveKeys.ARM64
