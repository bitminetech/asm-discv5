import ImportedProofs.Discv5HandleMessage.RISCV64Clear

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

def addressTrace (base q : Address) :=
  idDestTrace base ++ idOffsetTrace base q ++ copyIdArgsTrace base

def addressState (base work n off : Address) (s : Machine) :=
  let u := idDestState base work s
  let v := idOffsetState base off u
  copyIdArgsState base off work n v

theorem address_run {q work n off : Address}
    (region : RegionReady p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 67))
    (workPtr : s.regs.get? .x26 = some work) (len : s.regs.get? .x18 = some n)
    (ptr : s.regs.get? .x21 = some q)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (q+8#64))
    (arg : (ramView p s).read64 (q+8#64) = off) :
    BodyReplay base stop s (addressTrace base q)
      (addressState base work n off s) ∧
    Kept s (addressState base work n off s) ∧ (addressState base work n off s).regs.get? .PC = some (sitePC base 74) := by
  rw [view_word] at arg
  obtain ⟨a,ka⟩ := idDest_run region pc workPtr
  let u := idDestState base work s
  have regU : RegionReady p u base stop := fun t k e => region t (ka.trans k) e
  have addr : u.regs.get? .x21 = some q :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ptr
  obtain ⟨b,kb⟩ := idOffset_run regU (read_put _ _ _) addr (fun t k e => read t (ka.trans k) e) arg
  let v := idOffsetState base off u
  have regV : RegionReady p v base stop := fun t k e => regU t (kb.trans k) e
  have value : v.regs.get? .x11 = some off := advance_here _ _ _ _ (by decide)
  have w : v.regs.get? .x26 = some work := by
    simp (disch := decide) only [v,u,idOffsetState,idDestState,advance_other,workPtr]
  have n' : v.regs.get? .x18 = some n := by
    simp (disch := decide) only [v,u,idOffsetState,idDestState,advance_other,len]
  obtain ⟨c,kc⟩ := copyIdArgs_run regV (read_put _ _ _) value w n'
  exact ⟨(a.append b).append c,ka.trans (kb.trans kc),read_put _ _ _⟩

theorem address_args (base work n off : Address) (s : Machine) :
    let t := addressState base work n off s
    t.regs.get? .x10 = some (work+64) ∧
    t.regs.get? .x11 = some (work+9408+off) ∧
    t.regs.get? .x12 = some n ∧ t.mem = s.mem := by
  have eq : off + 9408 + work = work + 9408 + off := by ac_rfl
  simp (disch := decide) only [addressState,idDestState,idOffsetState,copyIdArgsState,
    advance_other,advance_here,eq]
  exact ⟨trivial,trivial,trivial,rfl⟩

end Discv5.HandleMessage.RISCV64
