import ImportedProofs.Discv5HashRISCV64.Fetch
import ImportedProofs.Discv5HashRISCV64.Calls

namespace Discv5.Hash.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
open Discv5.Bucket.RISCV64 (Access)

set_option maxRecDepth 1000000
set_option maxHeartbeats 2200000

def effectiveAddress (s : Machine) (site : Site) : Address :=
  match site.scalar with
  | .STORE (imm, _, .Regidx 2, _) | .LOAD (imm, .Regidx 2, _, _, _) =>
    (s.regs.get? .x2).getD 0 + imm.signExtend 64
  | _ => 0

def observeSite (base : Address) (s : Machine) (site : Site) : Access :=
  Discv5.Bucket.RISCV64.observe (base + BitVec.ofNat 64 site.offset) site (effectiveAddress s site)

structure FetchRights (linked : LinkedImage) (base : Address) (s : Machine) : Prop where
  memory : ∃ mapping : LinuxMapping, Loaded linked mapping base ∧
    ∀ address width, address.toNat + width ≤ base.toNat + 104 →
      base.toNat ≤ address.toNat → OrdinaryRead mapping s address width (.InstructionFetch ())
  fits : base.toNat + 104 ≤ 2^64
  aligned : base.toNat % 4 = 0
  compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s
  disabledLandingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s

inductive LocalReplay (linked : LinkedImage) (base : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : LocalReplay linked base s [] s
  | next {s t out : Machine} {rest : List Access} (site : Site) (member : site ∈ sites linked)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (continuation : LocalReplay linked base t rest out) :
    LocalReplay linked base s (observeSite base s site :: rest) out

theorem LocalReplay.append {linked : LinkedImage} {base : Address} {s t out : Machine} {xs ys : List Access}
    (a : LocalReplay linked base s xs t) (b : LocalReplay linked base t ys out) :
    LocalReplay linked base s (xs ++ ys) out := by
  induction a with
  | done => exact b
  | next site member pc fetch decode retire _ ih =>
    exact .next site member pc fetch decode retire (ih b)

private theorem even_pc {linked : LinkedImage} {site : Site} {base : Address}
    (member : site ∈ sites linked) (fits : base.toNat + 104 ≤ 2^64)
    (baseAligned : base.toNat % 4 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 site.offset) 0 = 0#1 := by
  have siteEven := (geometry member).1
  have siteBound := (geometry member).2.1
  rw [byte_extents] at siteBound
  apply halfword_aligned_of_toNat
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show site.offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + site.offset < 2^64 by omega)]
  omega

theorem local_step {linked : LinkedImage} {base : Address} {site : Site} {s updated : Machine}
    (member : site ∈ sites linked) (rights : FetchRights linked base s)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (executed : (Discv5.Bucket.RISCV64.executeScalar site.scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    {destination : Address} (next : updated.regs.get? .nextPC = some destination) :
    LocalReplay linked base s [observeSite base s site] (put updated .PC destination) := by
  obtain ⟨map, bytes, grants⟩ := rights.memory
  have even := even_pc member rights.fits rights.aligned
  have fetched := actual_fetch member bytes pc even rights.compressed grants rights.fits rights.aligned
  have decoding := decoded s rights.compressed rights.disabledLandingPads member
  have getPc : (get_arch_pc ()).run s = .ok (base + BitVec.ofNat 64 site.offset) s := run_read s .PC _ pc
  have retired : (retireDecoded site.encoding.width site.instr).run s =
      .ok true (put updated .PC destination) := by
    simp only [retireDecoded, run_bind, getPc, run_next_pc, scalar_of_site member, executed, run_tick _ _ next, run_pure]
  exact .next site member pc fetched decoding retired (.done _)

end Discv5.Hash.RISCV64
