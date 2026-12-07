import Proofs.Discv5ActionRISCV64Prepare

noncomputable section

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access pushState push_pc view)

set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

def prepArgs (p : Placement) (s : Machine) (base : Address) : Machine :=
  let u := pushState p s base 13
  let u := intoReg base 14 u .x26 (argScratch s)
  let u := intoReg base 15 u .x9 (argKind s)
  intoReg base 16 u .x18 (argSize s)

def bufferLoaded (p : Placement) (s : Machine) (base : Address) : Machine :=
  intoReg base 17 (prepArgs p s base) .x19 (buffer p s)

def countLoaded (p : Placement) (s : Machine) (base : Address) : Machine :=
  intoReg base 18 (bufferLoaded p s base) .x5 (readWord p s (countField p s))

def capacityLoaded (p : Placement) (s : Machine) (base : Address) : Machine :=
  intoReg base 19 (countLoaded p s base) .x6 (readWord p s (buffer p s))

def plain (base : Address) (i : SiteIndex) : Access :=
  Discv5.Bucket.RISCV64.observe (sitePC base i) (siteAt i) 0

def accessed (base : Address) (i : SiteIndex) (address : Address) : Access :=
  Discv5.Bucket.RISCV64.observe (sitePC base i) (siteAt i) address

def headerTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  [plain base 14, plain base 15, plain base 16, accessed base 17 (scratchField s),
    accessed base 18 (countField p s), accessed base 19 (buffer p s)]

theorem moved_arguments {p : Placement} {extent : Nat} {s : Machine} {base : Address} (entry : Entry p extent s base) :
    Replay base (link s) (pushState p s base 13) [plain base 14, plain base 15, plain base 16] (prepArgs p s base) ∧
    Frame p s (prepArgs p s base) := by
  let u := pushState p s base 13
  let a := intoReg base 14 u .x26 (argScratch s)
  let b := intoReg base 15 a .x9 (argKind s)
  have init := prologue_frame entry 13 (by decide)
  have pc14 : u.regs.get? .PC = some (sitePC base 14) := push_pc p s base 13
  have readScratch : (.x10 : Gpr).read u = some (argScratch s) :=
    (private_kept_gpr p s base 13 .x10 (by decide) (by decide) (by decide)).trans entry.scratchReg
  have at14 := move_at entry init 14 pc14 .x10 .x26 _ rfl readScratch
  have state15 := IntoReg.frame init base 14 .x26 (argScratch s) (by decide)
  have pc15 := (IntoReg.pc base 14 u .x26 (argScratch s)).trans (congrArg some (address_eq base 14 15 rfl))
  have readKind : (.x11 : Gpr).read a = some (argKind s) := by
    change (put (put (put u .nextPC _) .x26 _) .PC _).regs.get? .x11 = _
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    exact (private_kept_gpr p s base 13 .x11 (by decide) (by decide) (by decide)).trans entry.kindReg
  have at15 := move_at (u := a) entry state15 15 pc15 .x11 .x9 _ rfl readKind
  have state16 := IntoReg.frame state15 base 15 .x9 (argKind s) (by decide)
  have pc16 := (IntoReg.pc base 15 a .x9 (argKind s)).trans (congrArg some (address_eq base 15 16 rfl))
  have readSize : (.x12 : Gpr).read b = some (argSize s) := by
    change (put (put (put a .nextPC _) .x9 _) .PC _).regs.get? .x12 = _
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    change (put (put (put u .nextPC _) .x26 _) .PC _).regs.get? .x12 = _
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    exact (private_kept_gpr p s base 13 .x12 (by decide) (by decide) (by decide)).trans entry.sizeReg
  have at16 := move_at (u := b) entry state16 16 pc16 .x12 .x18 _ rfl readSize
  exact ⟨at14.append (at15.append at16), IntoReg.frame state16 base 16 .x18 _ (by decide)⟩

theorem copied_context (p : Placement) (s : Machine) (base : Address) :
    (.x26 : Gpr).read (prepArgs p s base) = some (argScratch s) := by
  simp only [prepArgs, intoReg, Gpr.read, Gpr.write, advance]
  repeat rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem loaded_base (p : Placement) (s : Machine) (base : Address) :
    (.x19 : Gpr).read (bufferLoaded p s base) = some (buffer p s) := by
  simp only [bufferLoaded, intoReg, Gpr.read, Gpr.write]
  rw [read_put_other _ _ _ _ (by decide), read_put]

theorem loaded_limit (p : Placement) (s : Machine) (base : Address) :
    (.x6 : Gpr).read (capacityLoaded p s base) = some (readWord p s (buffer p s)) := by
  simp only [capacityLoaded, intoReg, Gpr.read, Gpr.write]
  rw [read_put_other _ _ _ _ (by decide), read_put]

theorem readWord_congr (p : Placement) (a : Address) {s t : Machine} (same : s.mem = t.mem) :
    readWord p s a = readWord p t a := by
  unfold readWord view
  rw [same]

theorem read_headers {p : Placement} {extent : Nat} {s : Machine} {base : Address} (entry : Entry p extent s base) :
    Replay base (link s) (pushState p s base 13) (headerTrace p s base) (capacityLoaded p s base) ∧
    Frame p s (capacityLoaded p s base) := by
  obtain ⟨prior, current⟩ := moved_arguments entry
  let u := prepArgs p s base
  let a := bufferLoaded p s base
  let b := countLoaded p s base
  have pc17 : u.regs.get? .PC = some (sitePC base 17) :=
    (read_put _ .PC (fallPC base 16)).trans (congrArg some (address_eq base 16 17 rfl))
  have plainRAM (a : Address) : readWord p u a = readWord p (pushState p s base 13) a := rfl
  have scratch : readWord p u (scratchField s) = buffer p s := (plainRAM _).trans (push_scratch entry)
  have e17 := memory_load_at (u := u) entry current 17 pc17 .x26 .x19 16 rfl (argScratch s) (buffer p s)
    (copied_context p s base) (fun j fit => .inl (context_span entry j fit)) (context_aligned entry) scratch
  have aFrame := IntoReg.frame current base 17 .x19 (buffer p s) (by decide)
  have pc18 := (IntoReg.pc base 17 u .x19 (buffer p s)).trans (congrArg some (address_eq base 17 18 rfl))
  have aMem : a.mem = u.mem := IntoReg.mem base 17 u .x19 (buffer p s)
  have count : readWord p a (countField p s) = readWord p s (countField p s) :=
    (readWord_congr p _ aMem).trans ((plainRAM _).trans (push_buffer entry (count_span entry)))
  have e18 := memory_load_at (u := a) entry aFrame 18 pc18 .x19 .x5 16 rfl (buffer p s) _
    (loaded_base p s base) (fun j fit => .inr (.inr (count_span entry j fit))) (count_aligned entry) count
  have bFrame := IntoReg.frame aFrame base 18 .x5 (readWord p s (countField p s)) (by decide)
  have pc19 := (IntoReg.pc base 18 a .x5 (readWord p s (countField p s))).trans (congrArg some (address_eq base 18 19 rfl))
  have baseReg : (.x19 : Gpr).read b = some (buffer p s) := by
    change (put (put (put a .nextPC _) .x5 _) .PC _).regs.get? .x19 = _
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    exact loaded_base p s base
  have bMem : b.mem = a.mem := IntoReg.mem base 18 a .x5 (readWord p s (countField p s))
  have cap : readWord p b (buffer p s) = readWord p s (buffer p s) :=
    (readWord_congr p _ (bMem.trans aMem)).trans ((plainRAM _).trans (push_buffer entry (header_span entry)))
  have addressAt : buffer p s + (0 : BitVec 12).signExtend 64 = buffer p s := BitVec.add_zero _
  have e19 := memory_load_at (u := b) entry bFrame 19 pc19 .x19 .x6 0 rfl (buffer p s) (readWord p s (buffer p s))
    baseReg (by rw [addressAt]; exact fun j fit => .inr (.inr (header_span entry j fit)))
    (by rw [addressAt]; exact entry.bufferAligned)
    (by simpa only [addressAt] using cap)
  have seen17 : observed u (sitePC base 17) (siteAt 17) = accessed base 17 (scratchField s) := by
    have val := congrArg (fun r : Option Address => r.getD 0) (copied_context p s base)
    change (u.regs.get? .x26).getD 0 = argScratch s at val
    change Discv5.Bucket.RISCV64.observe (sitePC base 17) (siteAt 17) ((u.regs.get? .x26).getD 0 + 16#64) = _
    rw [val]
    rfl
  have seen18 : observed a (sitePC base 18) (siteAt 18) = accessed base 18 (countField p s) := by
    have val := congrArg (fun r : Option Address => r.getD 0) (loaded_base p s base)
    change (a.regs.get? .x19).getD 0 = buffer p s at val
    change Discv5.Bucket.RISCV64.observe (sitePC base 18) (siteAt 18) ((a.regs.get? .x19).getD 0 + 16#64) = _
    rw [val]
    rfl
  have seen19 : observed b (sitePC base 19) (siteAt 19) = accessed base 19 (buffer p s) := by
    have val := congrArg (fun r : Option Address => r.getD 0) baseReg
    change (b.regs.get? .x19).getD 0 = buffer p s at val
    change Discv5.Bucket.RISCV64.observe (sitePC base 19) (siteAt 19) ((b.regs.get? .x19).getD 0 + 0#64) = _
    rw [val, BitVec.add_zero]
    rfl
  rw [seen17] at e17
  rw [seen18] at e18
  rw [seen19] at e19
  exact ⟨prior.append (e17.append (e18.append e19)),
    IntoReg.frame bFrame base 19 .x6 _ (by decide)⟩

end Discv5.Action.RISCV64
