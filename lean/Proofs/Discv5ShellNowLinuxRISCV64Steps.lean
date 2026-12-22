import Requirements.Discv5ShellNowLinuxRISCV64
import Proofs.Discv5ShellNowLinuxRISCV64Scalar

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)

set_option linter.unusedSimpArgs false

theorem site_offset (i : Slot) : (siteAt i).offset < 52 :=
  Nat.lt_of_lt_of_le (show (siteAt i).offset < (siteAt i).offset + 2 by omega) (site_geometry i).2.1

theorem site_halfword {base : Address} (align : base.toNat % 4 = 0) (i : Slot) :
    Sail.BitVec.access (sitePC base i) 0 = 0#1 :=
  by
    apply halfword_aligned_of_toNat
    change (base + BitVec.ofNat 64 (siteAt i).offset).toNat % 2 = 0
    have small : (siteAt i).offset < 2^64 := by have k := site_offset i; omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have even := (site_geometry i).2.2.1
    omega

theorem Stable.refl (place : Placement) (base : Address) (s : Machine) : Stable place base s s :=
  ⟨Kept.refl s, MetadataFrame.refl _ _, fun _ _ => rfl⟩

theorem Stable.trans {place : Placement} {base : Address} {s t u : Machine}
    (before : Stable place base s t) (after : Stable place base t u) : Stable place base s u :=
  ⟨before.1.trans after.1, before.2.1.trans after.2.1,
    fun a pin => (after.2.2 a pin).trans (before.2.2 a pin)⟩

theorem stable_same {place : Placement} {base : Address} {s t : Machine}
    (kept : Kept s t) (same : t.mem = s.mem) : Stable place base s t :=
  ⟨kept, MetadataFrame.same same, fun a _ => congrArg (fun mem => mem[(place.backing a).toNat]?) same⟩

structure Cursor (place : Placement) (entry : Machine) (i : Slot) (rf : Registers) (s : Machine) : Prop where
  stable : Stable place (pc entry) entry s
  known : agrees s rf
  atPC : s.regs.get? .PC = some (sitePC (pc entry) i)

theorem Cursor.inside {place : Placement} {initial s : Machine} {i : Slot} {rf : Registers}
    (entry : Entry place initial) (atSite : Cursor place initial i rf s) : pc s ≠ link initial := by
  have inCode : (code (pc initial)).Contains (sitePC (pc initial) i) :=
    offset_in_region entry.codeExtent (site_offset i)
  have pcKnown : pc s = sitePC (pc initial) i := by simp only [pc, atSite.atPC, Option.getD_some]
  intro h
  exact entry.returnOutside ((pcKnown.symm.trans h) ▸ inCode)

theorem exec_scalar_of_site {site : Site} (member : site ∈ sites) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals rfl

def straight (base : Address) (i : Slot) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

theorem retire_at {s updated : Machine} (base : Address) (i : Slot) (target : Address)
    (atPC : s.regs.get? .PC = some (sitePC base i))
    (effect : (executeScalar (siteAt i).scalar).run (put s .nextPC (straight base i)) =
      .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true (put updated .PC target) := by
  have readPC : (get_arch_pc ()).run s = .ok (sitePC base i) s := run_read s .PC _ atPC
  simp only [straight] at effect
  simp only [retireDecoded, prepare, run_bind, readPC, run_next_pc,
    exec_scalar_of_site (site_listed i), effect, run_tick _ _ atNext, run_pure]

theorem replay_next {place : Placement} {c : ClockCompletion} {initial s updated : Machine}
    (entry : Entry place initial) (i : Slot) (rf : Registers) (atSite : Cursor place initial i rf s)
    (ordinary : i ≠ 4) (target : Address)
    (effect : (executeScalar (siteAt i).scalar).run (put s .nextPC (straight (pc initial) i)) =
      .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    Replay place c (pc initial) (sp initial) (link initial) s [ordinaryObservation (pc initial) i s]
      (put updated .PC target) := by
  have native := live_fetch entry.ram atSite.stable entry.image entry.codeExtent entry.codeAlignment i atSite.atPC
  exact .next i ordinary atSite.atPC (atSite.inside entry) native.1 native.2
    (retire_at (pc initial) i target atSite.atPC effect atNext) (.done _)

theorem put_stable {place : Placement} {base : Address} (s : Machine)
    (r : Register) (v : RegisterType r) (scratch : volatile r = true) :
    Stable place base s (put s r v) := stable_same (put_keeps s r v scratch) rfl

theorem step_register {place : Placement} {c : ClockCompletion} {initial s : Machine}
    (entry : Entry place initial) (i j : Slot) (rf : Registers) (atSite : Cursor place initial i rf s)
    (ordinary : i ≠ 4) (edge : straight (pc initial) i = sitePC (pc initial) j)
    (dst : GPR) (value : Address) (scratch : dst ≠ .ra)
    (effect : (executeScalar (siteAt i).scalar).run (put s .nextPC (straight (pc initial) i)) =
      .ok (.Retire_Success ()) (dst.write (put s .nextPC (straight (pc initial) i)) value)) :
    let t := put (dst.write (put s .nextPC (straight (pc initial) i)) value) .PC (sitePC (pc initial) j)
    Cursor place initial j (setReg rf dst value) t ∧ t.mem = s.mem ∧
    Replay place c (pc initial) (sp initial) (link initial) s [ordinaryObservation (pc initial) i s] t := by
  intro t
  let stage := put s .nextPC (straight (pc initial) i)
  let written := dst.write stage value
  have updated := agrees_write (putNext_agrees atSite.known (straight (pc initial) i)) dst value
  have stable : Stable place (pc initial) initial t :=
    ((atSite.stable.trans (put_stable s _ _ rfl)).trans
      (stable_same (dst.write_keeps stage value scratch) (dst.mem_write stage value))).trans
      (put_stable written _ _ rfl)
  have nextPC : written.regs.get? .nextPC = some (sitePC (pc initial) j) :=
    (dst.next_write stage value).trans ((read_put s _ _).trans (congrArg some edge))
  exact ⟨⟨stable, putPC_agrees updated _, read_put _ _ _⟩, dst.mem_write stage value,
    replay_next entry i rf atSite ordinary _ effect nextPC⟩

theorem Replay.append {place : Placement} {c : ClockCompletion} {base stack stop : Address}
    {s t u : Machine} {xs ys : List Observation}
    (left : Replay place c base stack stop s xs t) (right : Replay place c base stack stop t ys u) :
    Replay place c base stack stop s (xs ++ ys) u := by
  induction left with
  | done => exact right
  | next slot ordinary here inside fetched decoded retired _ ih =>
    exact .next slot ordinary here inside fetched decoded retired (ih right)
  | clock here inside fetched decoded trapped number clockId buffer _ ih =>
    exact .clock here inside fetched decoded trapped number clockId buffer (ih right)

end Discv5.ShellNow.LinuxRISCV64
