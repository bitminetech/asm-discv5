import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentSetupRun

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 12000

structure ScalarGuardSite (linked : LinkedImage) (site : Site) (offset : Nat) (i : Instruction) : Prop where
  member : site ∈ sites linked
  atOffset : site.offset = offset
  args : site.encoding.width = i.bytes
  projected : scalarOp site.instr = some i.op
  valid : validOperands i.op = true
  silent : ∀ s, i.op.accesses s = []

theorem ScalarGuardSite.path {linked : LinkedImage} {site : Site} {offset : Nat} {i : Instruction}
    (checked : ScalarGuardSite linked site offset i) {s : CPU}
    (pc : s.pc = wrappedAddress linked + BitVec.ofNat 64 offset)
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) extent = true) :
    LogicalLocalPath linked (wrappedAddress linked) s [site] (i.step s) := by
  have atPC : s.pc = wrappedAddress linked + BitVec.ofNat 64 site.offset := by
    rw [checked.atOffset]
    exact pc
  have bits : instructionBits s.mem s.pc = site.encoding.fetchResult := by
    rw [atPC, fetchWord checked.member loaded]
    cases site.encoding <;> rfl
  obtain ⟨even, fetch⟩ := localFetchPermissions checked.member atPC
    (wrapper_fits linked) (wrapper_aligned linked) loaded executable
  apply LogicalLocalPath.cons
  · exact ⟨checked.member, atPC, checked.projected, even, fetch, bits, checked.valid,
      fun a present => by rw [checked.silent] at present; simp at present⟩
  · rw [checked.args]
    cases i
    exact .nil _

def guardFirstSite (linked : LinkedImage) : Site :=
  (sites linked)[20]'(by cases linked <;> decide +kernel)

theorem guardFirst_checked (linked : LinkedImage) : ScalarGuardSite linked (guardFirstSite linked) 46 guardFirst := by
  refine ⟨List.getElem_mem _, ?_, ?_, ?_, ?_, ?_⟩
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · decide +kernel
  · intro s; rfl

def guardMinSite (linked : LinkedImage) : Site :=
  (sites linked)[22]'(by cases linked <;> decide +kernel)

theorem guardMin_checked (linked : LinkedImage) : ScalarGuardSite linked (guardMinSite linked) 54 guardMin := by
  refine ⟨List.getElem_mem _, ?_, ?_, ?_, ?_, ?_⟩
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · decide +kernel
  · intro s; rfl

def guardShortSite (linked : LinkedImage) : Site :=
  (sites linked)[23]'(by cases linked <;> decide +kernel)

theorem guardShort_checked (linked : LinkedImage) : ScalarGuardSite linked (guardShortSite linked) 56 guardShort := by
  refine ⟨List.getElem_mem _, ?_, ?_, ?_, ?_, ?_⟩
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · decide +kernel
  · intro s; rfl

def guardMaxSite (linked : LinkedImage) : Site :=
  (sites linked)[24]'(by cases linked <;> decide +kernel)

theorem guardMax_checked (linked : LinkedImage) : ScalarGuardSite linked (guardMaxSite linked) 60 guardMax := by
  refine ⟨List.getElem_mem _, ?_, ?_, ?_, ?_, ?_⟩
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · decide +kernel
  · intro s; rfl

def guardLongSite (linked : LinkedImage) : Site :=
  (sites linked)[25]'(by cases linked <;> decide +kernel)

theorem guardLong_checked (linked : LinkedImage) : ScalarGuardSite linked (guardLongSite linked) 64 guardLong := by
  refine ⟨List.getElem_mem _, ?_, ?_, ?_, ?_, ?_⟩
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · decide +kernel
  · intro s; rfl

#print axioms ScalarGuardSite.path

inductive GuardPath (linked : LinkedImage) : CPU → List Site → CPU → Prop where
  | done (s : CPU) : GuardPath linked s [] s
  | scalar {s t out : CPU} {site : Site} {tail : List Site}
      (h : LogicalLocalPath linked (wrappedAddress linked) s [site] t)
      (next : GuardPath linked t tail out) : GuardPath linked s (site :: tail) out
  | subtract {s out : CPU} {tail : List Site}
      (atPC : s.pc = wrappedAddress linked + 50#64)
      (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
      (fetch : Discv5.Reseed.RISCV64.WrapperFetchPermission s) (even : s.pc.toNat % 2 = 0)
      (next : GuardPath linked (reduced s) tail out) : GuardPath linked s (subtractSite :: tail) out

def guardSites (linked : LinkedImage) (s : CPU) : List Site :=
  let first := guardFirstSite linked
  if (s.reg 22#5).toNat < (s.reg 21#5).toNat then [first] else
  let count := [first, subtractSite, guardMinSite linked, guardShortSite linked]
  if (s.reg 22#5 - s.reg 21#5).toNat < 17 then count else
  count ++ [guardMaxSite linked, guardLongSite linked]

theorem guard_path {linked : LinkedImage} {s : CPU} (pc : s.pc = wrappedAddress linked + 46#64)
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) extent = true) :
    GuardPath linked s (guardSites linked s) (guardExit s) := by
  have first := (guardFirst_checked linked).path pc loaded executable
  unfold guardSites guardExit
  dsimp only
  split
  next under => exact .scalar first (.done _)
  next under =>
    let t := guardFirst.step s
    have firstStep : t = s.advance 4 := by
      simp [t, guardFirst, Instruction.step, Branch.taken, BitVec.ult, under]
    have tpc : t.pc = wrappedAddress linked + 50#64 := by
      simp [firstStep, pc, BitVec.add_assoc]
    have tMem : t.mem = s.mem := by rw [firstStep]; rfl
    have member : subtractSite ∈ sites linked := by
      simp only [sites, List.mem_cons]; tauto
    obtain ⟨even, fetch⟩ := localFetchPermissions member tpc (wrapper_fits linked)
      (wrapper_aligned linked) (tMem ▸ loaded) (tMem ▸ executable)
    let u := reduced t
    have uMem : u.mem = s.mem := (reduced_fields t).2.2.2.2.2.trans tMem
    have upc : u.pc = wrappedAddress linked + 54#64 := by
      rw [(reduced_fields t).1, tpc, BitVec.add_assoc]
      rfl
    have min := (guardMin_checked linked).path upc (uMem ▸ loaded) (uMem ▸ executable)
    let v := guardMin.step u
    have vMem : v.mem = s.mem := uMem
    have vpc : v.pc = wrappedAddress linked + 56#64 := by
      simp [v, guardMin, Instruction.step, upc, BitVec.add_assoc]
    have short := (guardShort_checked linked).path vpc (vMem ▸ loaded) (vMem ▸ executable)
    have count : v.reg 22#5 = s.reg 22#5 - s.reg 21#5 := by
      simp [v, guardMin, Instruction.step, u, reduced, firstStep, reg_put]
    change GuardPath linked s
      (if (s.reg 22#5 - s.reg 21#5).toNat < 17 then
        [guardFirstSite linked, subtractSite, guardMinSite linked, guardShortSite linked] else
        [guardFirstSite linked, subtractSite, guardMinSite linked, guardShortSite linked, guardMaxSite linked, guardLongSite linked])
      (if (v.reg 22#5).toNat < 17 then guardShort.step v else
        guardLong.step (guardMax.step (guardShort.step v)))
    rw [count]
    split
    next small => exact .scalar first (.subtract tpc (tMem ▸ loaded) fetch even
      (.scalar min (.scalar short (.done _))))
    next small =>
      let w := guardShort.step v
      have v17 : v.reg 17#5 = 17#64 := by simp [v, guardMin, Instruction.step, reg_put, show u.reg 0#5 = 0#64 from rfl]
      have wStep : w = v.advance 4 := by
        simp [w, guardShort, Instruction.step, Branch.taken, BitVec.ult, count, v17, small, -BitVec.toNat_sub]
      have wpc : w.pc = wrappedAddress linked + 60#64 := by simp [wStep, vpc, BitVec.add_assoc]
      have wMem : w.mem = s.mem := by rw [wStep]; exact vMem
      have max := (guardMax_checked linked).path wpc (wMem ▸ loaded) (wMem ▸ executable)
      let x := guardMax.step w
      have xMem : x.mem = s.mem := wMem
      have xpc : x.pc = wrappedAddress linked + 64#64 := by
        simp [x, guardMax, Instruction.step, wpc, BitVec.add_assoc]
      have long := (guardLong_checked linked).path xpc (xMem ▸ loaded) (xMem ▸ executable)
      exact .scalar first (.subtract tpc (tMem ▸ loaded) fetch even
        (.scalar min (.scalar short (.scalar max (.scalar long (.done _))))))

#print axioms guard_path

open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform SamePermission PeerWrite
  PeerLocalPath)

theorem ScheduledLocal.nativePath {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {base : Addr} {m final : RegisterMachine}
    {peers : List (Option (PeerWrite layout ordinary))} {block : List Site} {trace : List Access}
    (steps : ScheduledLocal layout ordinary linked base m peers block trace final) :
    PeerLocalPath layout ordinary m peers (block.map Site.instr) final := by
  induction steps with
  | nil => exact .nil _
  | cons _ _ _ _ ran writes _ _ ih => exact .cons ran writes ih

theorem LogicalLocalPath.permissions {linked : LinkedImage} {base : Addr} {s out : CPU}
    {block : List Site} (steps : LogicalLocalPath linked base s block out) :
    SamePermission s out := by
  induction steps with
  | nil => exact fun _ => rfl
  | cons _ _ ih => exact fun a => (Discv5.Reseed.RISCV64.step_keeps_permissions _ _ a).trans (ih a)

theorem GuardPath.scheduled {linked : LinkedImage} {s out initial : CPU} {block : List Site}
    (path : GuardPath linked s block out) {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {start m : RegisterMachine} (platform : PeerPlatform layout ordinary start initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree start m)
    (permissions : SamePermission initial s) (metadata : RAMFrame ordinary start m)
    (peers : List (Option (PeerWrite layout ordinary))) (count : peers.length = block.length) :
    ∃ final, PeerLocalPath layout ordinary m peers (block.map Site.instr) final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      SamePermission initial out := by
  have combine {m mid out : RegisterMachine} {peer : Option (PeerWrite layout ordinary)}
      {history : List (Option (PeerWrite layout ordinary))} {ast : instruction} {tail : List instruction}
      (first : PeerLocalPath layout ordinary m [peer] [ast] mid)
      (rest : PeerLocalPath layout ordinary mid history tail out) :
      PeerLocalPath layout ordinary m (peer :: history) (ast :: tail) out := by
    cases first with
    | cons ran frame next => cases next; exact .cons ran frame rest
  induction path generalizing m peers with
  | done => cases peers with
    | nil => exact ⟨m, .nil _, view, fun _ _ => rfl, RAMFrame.refl _ _, permissions⟩
    | cons => simp at count
  | @scalar s t out site tail one path ih => cases peers with
    | nil => simp at count
    | cons peer more =>
      obtain ⟨mid, stepped, v, sys, frame⟩ := one.scheduled platform view system permissions metadata [peer] rfl
      have nextRights : SamePermission initial t := fun p => (permissions p).trans (one.permissions p)
      obtain ⟨final, rest, v, sys', frame', rights⟩ :=
        ih v (system.trans sys) nextRights (metadata.trans frame) more (by simpa using count)
      exact ⟨final, combine stepped.nativePath rest, v, sys.trans sys', frame.trans frame', rights⟩
  | @subtract s out tail pc loaded fetch even path ih => cases peers with
    | nil => simp at count
    | cons peer more =>
      obtain ⟨mid, stepped, v, sys, frame, _⟩ :=
        subtract_scheduled platform pc loaded view system permissions metadata fetch even peer
      have nextRights : SamePermission initial (reduced s) := by
        simpa only [(reduced_fields s).2.2.2.2.2] using permissions
      obtain ⟨final, rest, v, sys', frame', rights⟩ :=
        ih v (system.trans sys) nextRights (metadata.trans frame) more (by simpa using count)
      exact ⟨final, combine stepped rest, v, sys.trans sys', frame.trans frame', rights⟩

#print axioms GuardPath.scheduled
end Discv5.MessageDecrypt.RISCV64
