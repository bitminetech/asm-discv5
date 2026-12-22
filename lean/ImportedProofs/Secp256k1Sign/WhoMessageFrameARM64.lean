import ImportedProofs.Secp256k1Sign.WhoRecordPairARM64

import ImportedProofs.Secp256k1Sign.WhoSealedARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64
open Discv5.RequestMessage.ARM64 (Entry completed stack nested temporary output source destination)
open SendMessage (Within Changes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 40000

variable {s t u v : State} {i : Input} {j : Nat} {l : LinkLayout}


open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (read8_of_cell)

attribute [local irreducible] invokeSite

theorem Intact.message {tr} (h : MessageCall l s i j u)
    (args : MessageArgs i j u) (old : Intact s i u)
    (first : Within ⟨(stack u).base,(stack u).size⟩ i.layout.stack)
    (second : Within ⟨(nested u).base,(nested u).size⟩ i.layout.stack)
    (en : Entry u) (run : completed u v tr) : Intact s i v := by
  have root := _root_.ARM64.discv5_request_message.equal
  have safe := root.memorySafety u v tr en run
  have valid := old.valid
  have frame (q : Address) (free : ¬held i q)
      (one : ¬(Region.mk (stack u).base (stack u).size).Contains q)
      (two : ¬(Region.mk (nested u).base (nested u).size).Contains q) :
      v.mem.cells q = u.mem.cells q := by
    have off : ¬messageWrites i q := by
      intro hit
      have room := valid.room
      have sub := SendMessage.offset_within (off := 5472) (n := 5581) valid.scratch.1
        (by omega) (by decide)
      exact free (.inr (sub.2 q (message_window valid hit)))
    apply safe.2.1 q
    rintro (a|b|tmp|out)
    · exact one a
    · exact two b
    · rw [temporary,source,args.work] at tmp
      exact off (.inl tmp)
    · rw [output,destination,args.work] at out
      exact off (.inr out)
  refine ⟨valid,old.free,old.queue.trans ⟨valid.actions.1,?_⟩,?_⟩
  · intro q hit
    apply read8_of_cell
    exact frame q (actions_free valid hit) (outside_actions valid first hit) (outside_actions valid second hit)
  · intro b hb
    apply Eq.trans _ (old.saved b hb)
    apply frame _ (old.free b hb)
    · change ¬(Region.mk (u.sp - 96) 96).Contains (s.sp - 96 + BitVec.ofNat 64 b)
      rw [h.stack]
      exact below_saved (s.sp - 96) 96 b (by omega)
    · change ¬(Region.mk (u.sp - 192) 96).Contains (s.sp - 96 + BitVec.ofNat 64 b)
      rw [h.stack]
      have addr : s.sp - 96 + BitVec.ofNat 64 b = s.sp - 96 - 96 + BitVec.ofNat 64 (96+b) := by
        rw [BitVec.ofNat_add]
        bv_omega
      rw [addr]
      rw [show s.sp - 96 - 192 = s.sp - 96 - 96 - 96 by bv_omega]
      exact below_saved (s.sp - 96 - 96) 96 (96+b) (by omega)

end Discv5.OnWhoareyou.ARM64
