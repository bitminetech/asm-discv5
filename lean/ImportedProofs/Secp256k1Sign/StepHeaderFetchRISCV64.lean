import ImportedProofs.Secp256k1Sign.StepFragmentRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000


variable {l : LinkLayout} {base : Word} {s : CPU} {xs ys : List Operation}

theorem item_fragment (l : LinkLayout) (pc : s.pc = base+74) :
    Fragment l base s (itemPath (remaining s) (sizeWord s)) := by
  have first := Fragment.atIndex (base := base) l 30 74 remainingCode rfl ⟨fun _ => rfl,⟨fun _ => rfl,trivial⟩⟩ pc
  obtain ⟨one,room,_,k⟩ := remaining_effect s base pc
  unfold itemPath
  split
  · exact first
  next small =>
    rw [if_neg small] at one
    have second := first.extend 33 84 sizeCode rfl ⟨fun _ => rfl,⟨fun _ => rfl,trivial⟩⟩ one
    obtain ⟨two,len,left,_,_⟩ := size_effect _ base one
    rw [k.size] at two len
    rw [room] at left
    split
    · exact second
    next tiny =>
      rw [if_neg tiny] at two
      have third := second.extend 36 94 alignCode rfl ⟨fun _ => rfl,trivial⟩ (by rw [run_append]; exact two)
      obtain ⟨three,sz,rem,_,_⟩ := alignment_effect _ base two
      rw [len] at three sz
      split
      · exact third
      next bad =>
        rw [if_neg bad] at three
        have fourth := third.extend 38 102 boundCode rfl trivial (by simp only [run_append]; exact three)
        obtain ⟨four,_,_,_⟩ := bound_effect _ base three
        rw [rem,left,sz] at four
        split
        · exact fourth
        next large =>
          rw [if_neg large] at four
          exact fourth.extend 39 106 kindCode rfl trivial (by simp only [run_append]; exact four)

theorem header_fragment (l : LinkLayout) (pc : s.pc = base+68) :
    Fragment l base s (headerPath s) := by
  let u := execute (gateCode.map ordinary) s
  obtain ⟨ip,_,k⟩ := gate_effect s base pc
  have pos : u.reg 22 = s.reg 22 := k.position
  have stop : u.reg 23 = s.reg 23 := k.args 23 (by decide)
  have left : remaining u = remaining s := by rw [remaining,remaining,pos,stop]
  have same : sizeWord u = sizeWord s := k.size
  rw [headerPath]
  apply (gate_fragment l pc).append
  split
  · exact .empty
  next more =>
    rw [if_neg more] at ip
    rw [← left,← same]
    exact item_fragment l ip

end Discv5.Step.RISCV64
