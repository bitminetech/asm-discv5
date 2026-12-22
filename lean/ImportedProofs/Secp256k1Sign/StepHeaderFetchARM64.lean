import ImportedProofs.Secp256k1Sign.StepFragmentARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000


variable {l : LinkLayout} {base : Word} {s : State} {xs ys : List Instr}

theorem Fragment.extend (h : Fragment l base s xs) (i : Nat) (ys : List Instr)
    (eq : ((instructions l).drop i).take ys.length = ys) (ok : straight ys = true)
    (pc : (runDecoded xs s).pc = base + BitVec.ofNat 64 (4 * i)) : Fragment l base s (xs ++ ys) :=
  h.append (.atIndex l i ys eq ok pc)

theorem item_fragment (l : LinkLayout) (pc : s.pc = base+100) (grant : readHeader s) :
    Fragment l base s (itemPath (remaining s) (sizeWord s)) := by
  have first := Fragment.atIndex (base := base) l 25 remainingCode rfl (by decide +kernel) pc
  obtain ⟨one,room,k⟩ := remaining_effect s base pc
  unfold itemPath
  split
  · exact first
  next small =>
    rw [if_neg small] at one
    have second := first.extend 28 sizeCode rfl (by decide +kernel) one
    have read := (grant (by rw [BitVec.lt_def] at small; change ¬_ < 16 at small; omega)).1
    obtain ⟨two,len,left,_⟩ := size_effect _ base one (by rw [k.position,k.memory]; exact read)
    rw [k.size] at two len
    rw [room] at left
    split
    · exact second
    next tiny =>
      rw [if_neg tiny] at two
      have third := second.extend 31 alignCode rfl (by decide +kernel) (by rw [run_append]; exact two)
      obtain ⟨three,a⟩ := alignment_effect _ base two
      rw [len] at three
      split
      · exact third
      next bad =>
        rw [if_neg bad] at three
        have fourth := third.extend 33 boundCode rfl (by decide +kernel)
          (by simp only [run_append]; exact three)
        obtain ⟨four,_⟩ := bound_effect _ base three
        rw [a.room,left,a.length,len] at four
        split
        · exact fourth
        next large =>
          rw [if_neg large] at four
          exact fourth.extend 35 kindCode rfl (by decide +kernel) (by simp only [run_append]; exact four)

theorem header_fragment (l : LinkLayout) (pc : s.pc = base+88)
    {b p n} (pending : Pending s.mem.read8 (position s) (limit s) b p n)
    (read : ∀ k, k+8 ≤ n → k%8 = 0 →
      s.mem.canRead (position s + BitVec.ofNat 64 k) 8 = true) :
    Fragment l base s (headerPath s) := by
  have first := Fragment.atIndex (base := base) l 22 gateCode rfl (by decide +kernel) pc
  obtain ⟨ip,k⟩ := gate_effect s base pc
  rw [headerPath]
  apply first.append
  split
  · exact .empty
  next more =>
    rw [if_neg more] at ip
    let u := runDecoded gateCode s
    have pos : position u = position s := k.position
    have stop : limit u = limit s := k.limit
    have left : remaining u = remaining s := by rw [remaining,remaining,pos,stop]
    have same : sizeWord u = sizeWord s := k.size
    rw [← left,← same]
    apply item_fragment l ip
    intro enough
    rw [left,remaining,pending.left] at enough
    rw [k.memory,pos]
    exact ⟨by simpa using read 0 (by omega) (by decide),read 8 enough (by decide)⟩

end Discv5.Step.ARM64
