import Proofs.Discv5PacketEncodeRISCV64Limit

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData view)

set_option maxRecDepth 34000
set_option maxHeartbeats 3500000

variable {linked : LinkedImage} {p : Placement} {base stop : Address} {s t : Machine}

def smallStatus (s : Machine) (base : Address) := advanceData s (base+116#64) .x10 1#64
def capacityRead (s : Machine) (base cap : Address) :=
  advanceData (smallStatus s base) (base+120#64) .x5 cap
def capacityTest (s : Machine) (base cap : Address) :=
  advanceData (capacityRead s base cap) (base+122#64) .x17 24#64
def capacityMid (s : Machine) (base cap : Address) :=
  branchState (capacityTest s base cap) (base+126#64)
def capacitySub (s : Machine) (base cap : Address) :=
  advanceData (capacityMid s base cap) (base+128#64) .x5 (cap-24#64)

def capacitySite (cap total : Address) : SiteIndex :=
  if cap < 24#64 then 159 else if cap - 24#64 < total then 159 else 48

def capacityState (linked : LinkedImage) (base : Address) (s : Machine) (cap total : Address) :=
  if cap < 24#64 then branchState (capacityTest s base cap) (base+498#64)
  else branchState (capacitySub s base cap) (sitePC linked base (if cap-24#64 < total then 159 else 48))

def capacityTrace (linked : LinkedImage) (base : Address) (s : Machine) (cap : Address) :=
  let first := [(s,siteAt linked 42),(smallStatus s base,siteAt linked 43),
     (capacityRead s base cap,siteAt linked 44),(capacityTest s base cap,siteAt linked 45)]
  if cap < 24#64 then first else first ++
    [(capacityMid s base cap,siteAt linked 46),(capacitySub s base cap,siteAt linked 47)]

theorem capacity_path (region : RouteReady linked p s base stop) (prior : Routing s t)
    {dst cap total : Address}
    (pc : t.regs.get? .PC = some (sitePC linked base 42))
    (output : s.regs.get? .x21 = some dst)
    (length : t.regs.get? .x24 = some total)
    (readable : ∀ u, Routing s u → WordRead p u dst)
    (loaded : mappedBytes (view p t) dst 8 = cap) :
    let u := capacityState linked base t cap total
    BodyReplay linked base stop t (capacityTrace linked base t cap) u ∧
    u.regs.get? .PC = some (sitePC linked base (capacitySite cap total)) ∧ Routing s u := by
  let a := smallStatus t base
  let b := capacityRead t base cap
  let c := capacityTest t base cap
  let d := capacityMid t base cap
  let e := capacitySub t base cap
  have pa : Routing s a := .data prior _ .x10 _ (by decide)
  have pb : Routing s b := .data pa _ .x5 _ (by decide)
  have pc' : Routing s c := .data pb _ .x17 _ (by decide)
  have s42 : BodyReplay linked base stop t [(t,siteAt linked 42)] a := by
    have run := add_register_immediate (region _ prior) 42 pc (.Regidx 0) (.Regidx 10) 1 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have s43 : BodyReplay linked base stop a [(a,siteAt linked 43)] b := by
    have zero : dst+(0 : BitVec 12).signExtend 64 = dst := BitVec.add_zero _
    have grant := readable _ (Routing.next pa (fallPC linked base 43))
    have run := load_dword (region _ pa) 43 (read_put _ _ _) (.Regidx 21) (.Regidx 5) 0 dst
      rfl ((pa.keeps .x21 (by decide)).trans output) (by rw [zero]; exact grant)
    have value : mappedBytes (view p a) dst 8 = cap := loaded
    dsimp only at run
    rw [zero,value,registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have s44 : BodyReplay linked base stop b [(b,siteAt linked 44)] c := by
    have run := add_register_immediate (region _ pb) 44 (read_put _ _ _) (.Regidx 0) (.Regidx 17) 24 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have room : c.regs.get? .x5 = some cap := by
    simp [c,capacityTest,capacityRead,advanceData,read_put_other,read_put]
  have bound : c.regs.get? .x17 = some 24#64 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have s45 := branch_path region pc' 45 159 46 (read_put _ _ _) (.Regidx 5) (.Regidx 17) 376 .BLTU
    rfl cap 24#64 room bound _ (unsigned_below _ _) rfl rfl
  by_cases short : cap < 24#64
  · simp only [capacityTrace,capacityState,capacitySite,if_pos short]
    rw [decide_eq_true short] at s45
    exact ⟨s42.append (s43.append (s44.append s45)),read_put _ _ _,.branch pc' _⟩
  simp only [capacityTrace,capacityState,capacitySite,if_neg short]
  rw [decide_eq_false short] at s45
  have pd : Routing s d := .branch pc' _
  have pe : Routing s e := .data pd _ .x5 _ (by decide)
  have s46 : BodyReplay linked base stop d [(d,siteAt linked 46)] e := by
    have current : d.regs.get? .x5 = some cap := by
      change (branchState c _).regs.get? .x5 = _
      simp [branchState,read_put_other,room]
    have run := add_register_immediate (region _ pd) 46 (read_put _ _ _) (.Regidx 5) (.Regidx 5)
      (-24) cap rfl current
    have sub : cap + (-24 : BitVec 12).signExtend 64 = cap-24#64 := by
      rw [BitVec.sub_eq_add_neg]; rfl
    rw [sub,registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have available : e.regs.get? .x5 = some (cap-24#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have size : e.regs.get? .x24 = some total := by
    simp [e,capacitySub,capacityMid,capacityTest,capacityRead,smallStatus,branchState,
      advanceData,read_put_other,length]
  have s47 := branch_path region pe 47 159 48 (read_put _ _ _) (.Regidx 5) (.Regidx 24) 370 .BLTU
    rfl (cap-24#64) total available size _ (unsigned_below _ _) rfl rfl
  simp only [decide_eq_true_eq] at s47
  exact ⟨(s42.append (s43.append (s44.append s45))).append (s46.append s47),
    read_put _ _ _,.branch pe _⟩

theorem capacity_result (linked : LinkedImage) (base : Address) (t : Machine) (cap total : Address) :
    let u := capacityState linked base t cap total
    u.regs.get? .x10 = some 1#64 ∧ u.regs.get? .x24 = t.regs.get? .x24 ∧
    u.regs.get? .x23 = t.regs.get? .x23 ∧ u.mem = t.mem := by
  dsimp only [capacityState]
  split <;> simp [capacitySub,capacityMid,capacityTest,capacityRead,smallStatus,branchState,
    advanceData,read_put_other,read_put] <;> rfl

end Discv5.PacketEncode.RISCV64
