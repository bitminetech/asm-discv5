import Requirements.Discv5ENRDecodeRISCV64

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Discv5.Reseed.RISCV64 (VirtualState NativeEffects PeerWrite)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

variable {linked : LinkedImage} {input : ByteList} {size : Nat}

variable {x y : Lane linked input size} {i : Nat} {tr : Trace}
  {out : RegisterMachine} {v : CPU}

theorem Finished.published (done : Finished x out v) : x.Published v :=
  ⟨done.code, done.short, done.publish⟩

theorem Finished.frame_exact (done : Finished x out v) (entry : Entry x) : x.NoOtherWrites v := by
  intro p stack output scratch
  apply done.frame
  intro writable
  exact (entry.writes p writable).elim stack (fun h => h.elim output scratch)

theorem Finished.scheduled (done : Finished x out v) (entry : Entry x)
    (path : x.Path i x.start tr out) : x.Scheduled i tr out v := by
  refine ⟨path, done.live.view, done.live.view.regs.pc.trans (congrArg some done.pc), path.inside ?_⟩
  rintro a hit rfl
  exact entry.continuation hit

theorem Entry.complete (entry : Entry x) (i : Nat) :
    ∃ tr out v, x.Scheduled i tr out v ∧ Finished x out v ∧ tr.steps ≤ decoderBound linked := by
  obtain ⟨tr, cost, ⟨out, v, path, done⟩, _⟩ :=
    Both.complete entry.toLoader entry.toLoader rfl i i
  exact ⟨tr, out, v, done.scheduled entry path, done, cost⟩

theorem Entry.paired (a : Entry x) (b : Entry y) (same : x.s.regs = y.s.regs) (i j : Nat) :
    ∃ tr left right u v, x.Scheduled i tr left u ∧ y.Scheduled j tr right v := by
  obtain ⟨tr, _, ⟨left, u, p, f⟩, ⟨right, v, q, g⟩⟩ :=
    Both.complete a.toLoader b.toLoader same i j
  exact ⟨tr, left, right, u, v, f.scheduled a p, g.scheduled b q⟩

theorem sufficient {input : ByteList} (h : 10240 ≤ size) :
    reference size input.bytes ≠ .bufferTooSmall := by
  unfold reference referenceUsing
  rw [if_neg (Nat.not_lt.mpr h)]
  split <;> simp

end Discv5.ENRDecode.RISCV64

namespace RISCV64.discv5_enr_decode

open Discv5.ENRDecode.RISCV64 (sufficient)

private theorem equal_core : Discv5.Baseline.Equal requirements where
  reference := by
    intro linked input size x entry tick
    obtain ⟨tr, out, v, run, done, _⟩ := entry.complete tick
    exact ⟨tr, out, v, run, done.published, sufficient⟩
  abi := by
    intro linked input size x entry tick
    obtain ⟨tr, out, v, run, done, _⟩ := entry.complete tick
    exact ⟨tr, out, v, run, done.pc, done.stack, done.live.fixed 3 (.inl rfl),
      done.live.fixed 4 (.inr rfl), done.kept, done.live.system⟩
  memorySafety := by
    intro linked input size x entry tick
    obtain ⟨tr, out, v, run, done, _⟩ := entry.complete tick
    have keep := done.frame_exact entry
    refine ⟨tr, out, v, run, run.1.inside (fun _ h => h), keep, done.live.frame, rfl, ?_⟩
    intro p hit
    exact keep p (fun h => x.buffers.inputStack p ⟨hit, h⟩)
      (fun h => x.buffers.inputOutput p ⟨hit, h⟩) (fun h => x.buffers.inputScratch p ⟨hit, h⟩)
  termination := by
    intro linked input size x entry tick
    obtain ⟨tr, out, v, run, _, cost⟩ := entry.complete tick
    exact ⟨tr, out, v, run, cost⟩
  concurrency := by
    intro linked input size x entry tick
    obtain ⟨tr, out, v, run, _⟩ := entry.complete tick
    exact ⟨tr, out, v, run, run.1.protected⟩
  publicTrace := by
    intro linked input size x y left right
    exact left.paired right
  disclosure := by
    intro linked input size x entry tick
    obtain ⟨tr, out, v, run, done, _⟩ := entry.complete tick
    exact ⟨tr, out, v, run, done.published, done.frame_exact entry⟩
  timing := by
    intro linked input size x y left right regs i j cost
    obtain ⟨tr, a, b, u, v, p, q⟩ := left.paired right regs i j
    exact ⟨tr, tr, a, b, u, v, p, q, rfl⟩
  effects := by
    intro linked input size x entry tick
    obtain ⟨tr, out, v, run, done, _⟩ := entry.complete tick
    exact ⟨tr, out, v, run, done.live.effects⟩

theorem equal : Discv5.Baseline.Equal requirements :=
  (And.intro equal_core (@rfl _ (@Discv5.IDVerify.Supplier.RISCV64.SamePublic.serial))).1

end RISCV64.discv5_enr_decode
