import Proofs.Discv5ShellCloseLinuxRISCV64Decode
import Proofs.Discv5ShellNowLinuxRISCV64Scalar
import Proofs.Discv5ENREndpointRISCV64RAM

namespace Discv5.ShellClose.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch Discv5.ShellClose.Linux
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (GPR Registers agrees setReg pc sp link userEnvCall)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

private instance (i : Slot) : Decidable (ValidSite imageBytes 28 (siteAt i)) := by
  unfold ValidSite
  cases (siteAt i).encoding <;> infer_instance

theorem site_geometry (i : Slot) : ValidSite imageBytes 28 (siteAt i) := by
  exact (by decide +kernel : ∀ j : Slot, ValidSite imageBytes 28 (siteAt j)) i

theorem live_fetch {place : Placement} {base origin : Address} {initial s : Machine}
    (boundary : LinuxBoundary place base origin initial) (stable : Stable place base initial s)
    (loaded : ImageMapped place.executable base imageBytes) (extent : (code base).Valid)
    (aligned : base.toNat % 4 = 0) (i : Slot) (here : s.regs.get? .PC = some (sitePC base i)) :
    (fetch ()).run s = .ok (siteAt i).encoding.fetchResult s ∧
    (siteAt i).encoding.decode.run s = .ok (siteAt i).instr s := by
  obtain ⟨compressed, landingPads⟩ := boundary.profile s stable
  exact ⟨fetch_site extent aligned loaded compressed
      (fun a w width spans => (boundary.fetchRAM s stable a w width spans).ordinary)
      (site_geometry i) here,
    decoded_with_extensions s compressed landingPads (site_listed i)⟩

theorem site_offset (i : Slot) : (siteAt i).offset < 28 := by
  have bound := (site_geometry i).2.1
  omega

theorem site_halfword {base : Address} (align : base.toNat % 2 = 0) (i : Slot) :
    Sail.BitVec.access (sitePC base i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  change (base + BitVec.ofNat 64 (siteAt i).offset).toNat % 2 = 0
  have small : (siteAt i).offset < 2^64 := by have k := site_offset i; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  have even := (site_geometry i).2.2.1
  omega

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {a b c : Machine} (before : Kept a b) (after : Kept b c) : Kept a c :=
  ⟨fun r h => (after.registers r h).trans (before.registers r h), after.tags.trans before.tags,
    after.output.trans before.output, after.counter.trans before.counter, after.choice.trans before.choice⟩

theorem put_keeps (s : Machine) (r : Register) (v : RegisterType r) (scratch : volatile r = true) :
    Kept s (put s r v) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro q h
  apply read_put_other
  intro equal
  subst q
  rw [scratch] at h
  contradiction

theorem Stable.refl (place : Placement) (base : Address) (s : Machine) : Stable place base s s :=
  ⟨Kept.refl s, MetadataFrame.refl _ _, fun _ _ => rfl⟩

theorem Stable.trans {place : Placement} {base : Address} {s t u : Machine}
    (before : Stable place base s t) (after : Stable place base t u) : Stable place base s u :=
  ⟨before.1.trans after.1, before.2.1.trans after.2.1,
    fun a pin => (after.2.2 a pin).trans (before.2.2 a pin)⟩

theorem stable_same {place : Placement} {base : Address} {s t : Machine}
    (kept : Kept s t) (same : t.mem = s.mem) : Stable place base s t :=
  ⟨kept, MetadataFrame.same same, fun a _ => congrArg (fun mem => mem[(place.backing a).toNat]?) same⟩

theorem put_stable {place : Placement} {base : Address} (s : Machine)
    (r : Register) (v : RegisterType r) (scratch : volatile r = true) :
    Stable place base s (put s r v) := stable_same (put_keeps s r v scratch) rfl

structure Cursor (place : Placement) (entry : Machine) (i : Slot) (rf : Registers) (s : Machine) : Prop where
  stable : Stable place (pc entry) entry s
  known : agrees s rf
  atPC : s.regs.get? .PC = some (sitePC (pc entry) i)

theorem Cursor.inside {place : Placement} {initial s : Machine} {i : Slot} {rf : Registers}
    {owned : Option Socket} {table : DescriptorTable}
    (entry : Entry place owned table initial) (atSite : Cursor place initial i rf s) : pc s ≠ link initial := by
  have inCode : (code (pc initial)).Contains (sitePC (pc initial) i) :=
    offset_in_region entry.codeValid (site_offset i)
  have pcKnown : pc s = sitePC (pc initial) i := by simp only [pc, atSite.atPC, Option.getD_some]
  intro h
  exact entry.returnOutside ((pcKnown.symm.trans h) ▸ inCode)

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

theorem replay_next {place : Placement} {c : Completion} {initial s updated : Machine}
    {owned : Option Socket} {table : DescriptorTable}
    (entry : Entry place owned table initial) (i : Slot) (rf : Registers) (atSite : Cursor place initial i rf s)
    (ordinary : i ≠ 6) (target : Address)
    (effect : (executeScalar (siteAt i).scalar).run (put s .nextPC (straight (pc initial) i)) =
      .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    Replay c (pc initial) (link initial) s [observe (pc initial) i s] (put updated .PC target) := by
  have native := live_fetch entry.ram atSite.stable entry.loaded entry.codeValid entry.codeAligned i atSite.atPC
  exact .next i ordinary atSite.atPC (atSite.inside entry) native.1 native.2
    (retire_at (pc initial) i target atSite.atPC effect atNext) (.done _)

theorem Replay.append {c : Completion} {base stop : Address}
    {s t u : Machine} {xs ys : List Observation}
    (left : Replay c base stop s xs t) (right : Replay c base stop t ys u) :
    Replay c base stop s (xs ++ ys) u := by
  induction left with
  | done => exact right
  | next slot ordinary here inside fetched decoded retired _ ih =>
    exact .next slot ordinary here inside fetched decoded retired (ih right)
  | close here inside fetched decoded trapped number _ ih =>
    exact .close here inside fetched decoded trapped number (ih right)

end Discv5.ShellClose.LinuxRISCV64
