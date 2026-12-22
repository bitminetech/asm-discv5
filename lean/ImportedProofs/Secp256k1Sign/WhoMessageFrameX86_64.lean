import ImportedProofs.Secp256k1Sign.WhoRecordPairX86_64

import ImportedProofs.Secp256k1Sign.WhoSealedX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.RequestMessage.X86_64 (Entry completed stack nested temporary output source destination)
open SendMessage (Within Changes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 40000

variable {s t u v : Cpu} {i : Input} {j : Nat} {l : LinkLayout}


open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.X86_64 (savedBase)
attribute [local irreducible] invokeSite

theorem Intact.message {g tr} (h : MessageCall l s i j u)
    (args : MessageArgs i j u) (old : Intact s i u)
    (first : Within ⟨(stack u).base,(stack u).size⟩ i.layout.stack)
    (second : Within ⟨(nested u).base,(nested u).size⟩ i.layout.stack)
    (en : Entry g u) (run : completed u v tr) : Intact s i v := by
  have root := _root_.X86_64.discv5_request_message.equal
  have safe := root.memorySafety g u v tr en run
  have valid := old.valid
  have frame (q : Address) (free : ¬held i q)
      (one : ¬(Region.mk (stack u).base (stack u).size).Contains q)
      (two : ¬(Region.mk (nested u).base (nested u).size).Contains q) :
      (byteView v.mem).read8 q = (byteView u.mem).read8 q := by
    have off : ¬messageWrites i q := by
      intro hit
      have room := valid.room
      have sub := SendMessage.offset_within (off := 5472) (n := 5581) valid.scratch.1
        (by omega) (by decide)
      exact free (.inr (sub.2 q (message_window valid hit)))
    apply safe.2 q
    rintro ⟨reg,mem,hit⟩
    simp only [RequestMessage.X86_64.writeRegions,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact one hit
    · exact two hit
    · rw [temporary,source,args.work] at hit
      exact off (.inl hit)
    · rw [output,destination,args.work] at hit
      exact off (.inr hit)
  refine ⟨valid,old.free,old.actions,old.queue.trans ⟨valid.actions.1,?_⟩,?_⟩
  · intro q hit
    exact frame q (actions_free valid hit) (outside_actions valid first hit) (outside_actions valid second hit)
  · intro b hb
    apply Eq.trans _ (old.saved b hb)
    apply frame _ (old.free b hb)
    · change ¬(Region.mk (u.regs.rsp - 64) 64).Contains (savedBase s + BitVec.ofNat 64 b)
      rw [h.stack]
      have addr : savedBase s + BitVec.ofNat 64 b = s.regs.rsp - 64 + BitVec.ofNat 64 (16+b) := by
        change s.regs.rsp - 48#64 + _ = _
        rw [BitVec.ofNat_add]
        bv_omega
      rw [addr]
      exact below_saved (s.regs.rsp - 64) 64 (16+b) (by omega)
    · change ¬(Region.mk (u.regs.rsp - 128) 64).Contains (savedBase s + BitVec.ofNat 64 b)
      rw [h.stack]
      have addr : savedBase s + BitVec.ofNat 64 b = s.regs.rsp - 64 - 64 + BitVec.ofNat 64 (80+b) := by
        change s.regs.rsp - 48#64 + _ = _
        rw [BitVec.ofNat_add]
        bv_omega
      rw [addr]
      rw [show s.regs.rsp - 64 - 128 = s.regs.rsp - 64 - 64 - 64 by bv_omega]
      exact below_saved (s.regs.rsp - 64 - 64) 64 (80+b) (by omega)

end Discv5.OnWhoareyou.X86_64
