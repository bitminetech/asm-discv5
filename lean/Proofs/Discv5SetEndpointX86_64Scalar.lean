import Proofs.Discv5SetEndpointX86_64
import Models.Discv5SetEndpointX86_64Boundary
import Proofs.Discv5BucketX86_64Memory
import Proofs.Discv5IPLANX86_64Steps

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

theorem Replay.append {loan : Grants} {base stop : Address} {s u t : Cpu} {head tail : List Event}
    (first : Replay loan base stop s head u) (last : Replay loan base stop u tail t) :
    Replay loan base stop s (head ++ tail) t := by
  induction first with
  | done => exact last
  | next i live inside pc fetched _ ih => exact .next i live inside pc fetched (ih last)
  | entrySet i site pc link ready native _ ih =>
    simpa only [List.append_assoc] using Replay.entrySet i site pc link ready native (ih last)
  | storeBE pc link ready native _ ih =>
    simpa only [List.append_assoc] using Replay.storeBE pc link ready native (ih last)

theorem site_inside {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site) :
    (callerCode s).Contains (sitePC s.rip i) := by
  exact offset_in (entry.textValid _ (by simp [codeRegions]))
    ((show ∀ j : Site, offsets[j.val]! < Image.x86_64.length from by decide +kernel) i)

theorem canonical_site {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site) :
    canonical (sitePC s.rip i) = true :=
  (entry.textGranted _ (by simp [codeRegions]) _ (site_inside entry i)).2

def marked (base : Address) (i : Site) : Event :=
  .caller ⟨sitePC base i, (instructionAt i).len, none, none⟩

structure Cursor (base : Address) (i : Site) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  live : s.ms = none
  pc : s.rip = sitePC base i

theorem site_add (base : Address) (i j : Site) (n : Address)
    (next : BitVec.ofNat 64 offsets[i.val]! + n = BitVec.ofNat 64 offsets[j.val]!) :
    sitePC base i + n = sitePC base j := by
  simpa only [sitePC, BitVec.add_assoc] using congrArg (base + ·) next

theorem retire_at {g : Grants} {initial s t : Cpu} {i : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (effect : step (instructionAt i) s = t)
    (trace : observe s (instructionAt i) = e) : Replay g initial.rip (continuation initial) s [.caller e] t := by
  have away : s.rip ≠ continuation initial := by
    intro equality
    exact entry.returnOutside _ (by simp [codeRegions]) (equality ▸ cursor.pc ▸ site_inside entry i)
  have run : Replay g initial.rip (continuation initial) s _ (step (instructionAt i) s) :=
    .next i cursor.live away cursor.pc (fetch_at cursor.loaded i cursor.pc) (.done _)
  rwa [trace, effect] at run

theorem branch_at {g : Grants} {initial s : Cpu} {i j : Site}
    (entry : Entry g initial) (cursor : Cursor initial.rip i s)
    (cc : Cc) (d : Address) (len : Nat) (taken : Bool)
    (op : instructionAt i = ⟨.jcc cc d,len⟩) (test : cc.eval s.flags = taken)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len + (if taken then d else 0#64) =
      BitVec.ofNat 64 offsets[j.val]!) :
    Replay g initial.rip (continuation initial) s [marked initial.rip i] (s.setRip (sitePC initial.rip j)) := by
  have effect : step (instructionAt i) s = s.setRip (sitePC initial.rip j) := by
    have allowed (h : cc.eval s.flags = true) : canonical (s.rip + BitVec.ofNat 64 len + d) = true := by
      have yes := test.symm.trans h
      have offset := site_add initial.rip i j (BitVec.ofNat 64 len + d) (by simpa [yes, BitVec.add_assoc] using edge)
      rw [cursor.pc, BitVec.add_assoc, offset]
      exact canonical_site entry j
    rw [op, step_jcc cc d cursor.live allowed, test]
    cases taken
    · change s.setRip (s.rip + BitVec.ofNat 64 len) = _
      rw [cursor.pc, site_add _ i j _ (by simpa using edge)]
    · change s.setRip (s.rip + BitVec.ofNat 64 len + d) = _
      rw [cursor.pc, BitVec.add_assoc, site_add _ i j _ (by simpa [BitVec.add_assoc] using edge)]
  have obs : observe s (instructionAt i) = ⟨sitePC initial.rip i,(instructionAt i).len,none,none⟩ := by
    rw [op]
    exact congrArg (fun pc => (⟨pc,len,none,none⟩ : Access)) cursor.pc
  exact retire_at entry cursor effect obs

theorem jump_at {g : Grants} {initial s : Cpu} {i j : Site}
    (entry : Entry g initial) (cursor : Cursor initial.rip i s) (d : Address)
    (op : instructionAt i = ⟨.jmp (.rel d),2⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + (2#64+d) = BitVec.ofNat 64 offsets[j.val]!) :
    Replay g initial.rip (continuation initial) s [marked initial.rip i] (s.setRip (sitePC initial.rip j)) := by
  have target : s.rip + 2#64 + d = sitePC initial.rip j := by
    rw [cursor.pc, BitVec.add_assoc, site_add _ i j _ edge]
  have effect : step (instructionAt i) s = s.setRip (sitePC initial.rip j) := by
    have allowed : canonical (s.rip+BitVec.ofNat 64 2+d) = true := target.symm ▸ canonical_site entry j
    rw [op, step_jmp_rel d cursor.live allowed]
    exact congrArg s.setRip target
  have obs : observe s (instructionAt i) = ⟨sitePC initial.rip i,(instructionAt i).len,none,none⟩ := by
    rw [op]
    exact congrArg (fun pc => (⟨pc,2,none,none⟩ : Access)) cursor.pc
  exact retire_at entry cursor effect obs


end Discv5.SetEndpoint.X86_64
