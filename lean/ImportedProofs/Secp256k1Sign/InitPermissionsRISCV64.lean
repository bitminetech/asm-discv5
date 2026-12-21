import ImportedProofs.Secp256k1Sign.InitReportRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Imported.Secp256k1PublicKey.RISCV64
open Discv5.Reseed.RISCV64 (SamePermission step_keeps_permissions)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild.Change (window)
open Discv5.Baseline (Address)

set_option maxRecDepth 49000
set_option maxHeartbeats 4400000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel} {s t u v last : CPU}
    {a : Config} {d : Fn} {z : StageStates} {tr : StageTrace}

def KeepsX (p : LeafPlan f) (s t : CPU) :=
  ∀ i < (bytes p.link).length, let q := f.base + BitVec.ofNat 64 i
    t.mem.perm q = s.mem.perm q

theorem KeepsX.cells (h : ∀ i < (bytes p.link).length, let q := f.base + BitVec.ofNat 64 i
    t.mem.cells q = s.mem.cells q) : KeepsX p s t := by
  intro i hi
  dsimp only
  unfold Arm64.Memory.perm
  rw [h i hi]

theorem KeepsX.same (eq : t.mem = s.mem) : KeepsX p s t := by
  intro i _
  dsimp only
  rw [eq]

theorem KeepsX.trans (h : KeepsX p s t) (k : KeepsX p t u) : KeepsX p s u :=
  fun i hi => (k i hi).trans (h i hi)

theorem KeepsX.invoke {e : Edge} (h : SamePermission (invoke p.link f e s) t) : KeepsX p s t := by
  intro i _
  dsimp only
  have eq := h (f.base + BitVec.ofNat 64 i)
  rw [invoke_memory] at eq
  exact eq.symm

theorem Launch.permissions (_h : Launch p s a) : KeepsX p s (startCPU s) := by
  have keep (ops : List Instruction) (u : CPU) :
      SamePermission u (ops.foldl (fun v op => op.step v) u) := by
    induction ops generalizing u with
    | nil => exact fun _ => rfl
    | cons i ops ih => exact fun q => (step_keeps_permissions i u q).trans (ih _ q)
  exact fun i _ => (keep prepare s (f.base + BitVec.ofNat 64 i)).symm

theorem ZeroRun.permissions {e len tr} {r : ZeroLoan p e s}
    (h : ZeroRun r len t tr) : KeepsX p s t := by
  obtain ⟨_,_,proj,rfl⟩ := h
  exact KeepsX.invoke proj.same

theorem CopyRun.permissions {e len tr} {r : CopyLoan p e s}
    (h : CopyRun r len t tr) : KeepsX p s t := by
  obtain ⟨_,_,proj,rfl⟩ := h
  exact KeepsX.invoke proj.same

theorem EntryRun.permissions {e tr} {r : EntryLoan g e s}
    (h : EntryRun r t tr) : KeepsX p s t := by
  obtain ⟨_,_,proj,rfl⟩ := h.run
  exact KeepsX.invoke proj.same

theorem EndpointRun.permissions {e tr} {r : EndpointLoan g e s}
    (h : EndpointRun r t tr) : KeepsX p s t := by
  obtain ⟨_,_,proj,rfl⟩ := h.run
  exact KeepsX.invoke proj.same

theorem Started.permissions {tr} (h : Started p s u v a tr)
    (off : OutsideKey p f.base (bytes p.link).length) : KeepsX p (atKey u) v := by
  obtain ⟨r,m,run⟩ := h.key
  apply KeepsX.cells
  intro i hi
  let b := f.base + BitVec.ofNat 64 i
  have sp : r.key.cpu.reg 2 = f.sp := by
    rw [r.entered]
    exact (h.site.sitePC.invoke_fixed (l := p.link)).stack
  have dst : r.key.cpu.reg 11 = f.stage + 32 := by
    rw [r.entered,← h.site.dst]
    simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg]
  have st : ¬ (fullStack r.key.cpu).Contains b := by rw [fullStack,sp]; exact off.stack i hi
  have de : ¬ (outputArea r.key.cpu).Contains b := by rw [outputArea,dst]; exact off.destination i hi
  have keep := run.post.frame b st de
  rw [r.entered,invoke_memory] at keep
  exact keep

theorem PointRun.permissions {tr} (h : PointRun p s u v a d tr)
    (off : OutsidePoint p u f.base (bytes p.link).length) : KeepsX p (atExpand u) v := by
  apply KeepsX.cells
  intro i hi
  have keep := h.point.2.frame _ (off i hi).1 (off i hi).2
  rw [invoke_memory] at keep
  exact keep

theorem DigestRun.permissions {ts} (h : DigestRun p s t a d ts)
    (off : OutsideDigest p s f.base (bytes p.link).length) : KeepsX p s t := by
  obtain ⟨_,_,done⟩ := h.call
  apply KeepsX.cells
  intro i hi
  have keep := done.2.2.2.2.2.2 _ (off i hi)
  rw [invoke_memory] at keep
  exact keep

theorem SeedRun.permissions {ts} (h : SeedRun p label s t a d ts) : KeepsX p s t := by
  obtain ⟨_,_,run⟩ := h.call
  exact KeepsX.invoke run.rights

end Discv5.Init.RISCV64
