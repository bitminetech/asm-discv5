import ImportedProofs.Secp256k1Sign.StepBoundsARM64
import ImportedProofs.Secp256k1Sign.StepPending

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

theorem Kept.position {s t : State} (h : Kept s t) : ARM64.position t = ARM64.position s :=
  h.args 24 (by decide)

theorem Kept.limit {s t : State} (h : Kept s t) : ARM64.limit t = ARM64.limit s :=
  h.args 25 (by decide)

theorem Kept.size {s t : State} (h : Kept s t) : sizeWord t = sizeWord s := by
  rw [sizeWord,sizeWord,h.position,h.memory]

theorem Kept.kind {s t : State} (h : Kept s t) : kindWord t = kindWord s := by
  rw [kindWord,kindWord,h.position,h.memory]

def itemPath (room size : Word) : List Instr :=
  if room < 16 then remainingCode
  else if size < 16 then remainingCode ++ sizeCode
  else if size &&& 7 ≠ 0 then remainingCode ++ sizeCode ++ alignCode
  else if room < size then remainingCode ++ sizeCode ++ alignCode ++ boundCode
  else remainingCode ++ sizeCode ++ alignCode ++ boundCode ++ kindCode

theorem item_prefix (l : LinkLayout) (room size : Word) :
    ((instructions l).drop 25).take (itemPath room size).length = itemPath room size := by
  unfold itemPath
  split_ifs <;> rfl

def readHeader (s : State) :=
  16 ≤ (remaining s).toNat →
    s.mem.canRead (position s) 8 = true ∧ s.mem.canRead (position s+8) 8 = true

def classified (base : Word) (t : State) : Head → Prop
  | .done => t.pc = base+460
  | .malformed => t.pc = base+680
  | .item size kind => t.pc = base+144 ∧ t.readReg64 .x10 = size ∧ t.readReg64 .x11 = kind

theorem item_effect (s : State) (base : Word) (pc : s.pc = base+100)
    (more : ¬limit s ≤ position s) (grant : readHeader s) :
    let t := runDecoded (itemPath (remaining s) (sizeWord s)) s
    Kept s t ∧ classified base t (inspect s.mem.read64 (position s) (limit s)) := by
  obtain ⟨one,room,k⟩ := remaining_effect s base pc
  unfold inspect
  rw [if_neg more]
  change (let t := runDecoded (itemPath (remaining s) (sizeWord s)) s
          Kept s t ∧ classified base t
            (if remaining s < 16 then .malformed else if sizeWord s < 16 then .malformed
             else if sizeWord s &&& 7 ≠ 0 then .malformed
             else if remaining s < sizeWord s then .malformed else .item (sizeWord s) (kindWord s)))
  unfold itemPath
  by_cases small : remaining s < 16
  · rw [if_pos small,if_pos small]
    rw [if_pos small] at one
    exact ⟨k,one⟩
  rw [if_neg small,if_neg small]
  rw [if_neg small] at one
  obtain ⟨read,tag⟩ := grant (by rw [BitVec.lt_def] at small; change ¬_ < 16 at small; omega)
  obtain ⟨two,len,left,j⟩ := size_effect _ base one (by rw [k.position,k.memory]; exact read)
  rw [k.size] at two len
  rw [room] at left
  by_cases tiny : sizeWord s < 16
  · rw [if_pos tiny,if_pos tiny,run_append]
    rw [if_pos tiny] at two
    exact ⟨k.trans j,two⟩
  rw [if_neg tiny,if_neg tiny]
  rw [if_neg tiny] at two
  obtain ⟨three,a⟩ := alignment_effect _ base two
  rw [len] at three
  have pre := (k.trans j).trans a.toKept
  by_cases bad : sizeWord s &&& 7 ≠ 0
  · rw [if_pos bad,if_pos bad,run_append,run_append]
    rw [if_pos bad] at three
    exact ⟨pre,three⟩
  rw [if_neg bad,if_neg bad]
  rw [if_neg bad] at three
  obtain ⟨four,b⟩ := bound_effect _ base three
  rw [a.room,left,a.length,len] at four
  have safe := pre.trans b.toKept
  by_cases large : remaining s < sizeWord s
  · rw [if_pos large,if_pos large,run_append,run_append,run_append]
    rw [if_pos large] at four
    exact ⟨safe,four⟩
  rw [if_neg large,if_neg large,run_append,run_append,run_append,run_append]
  rw [if_neg large] at four
  obtain ⟨five,kind,c⟩ := kind_effect _ base four (by rw [safe.memory,safe.position]; exact tag)
  exact ⟨safe.trans c.toKept,five,c.length.trans (b.length.trans (a.length.trans len)),kind.trans safe.kind⟩

end Discv5.Step.ARM64
