import ImportedProofs.Secp256k1Decompress.X86_64.Publish
import ImportedProofs.Secp256k1Decompress.X86_64.AffineReturn
import Proofs.Poly1305.X86AeadMacArgs

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted execute_append data_grants_append loadWord saveWord
  load_word_effect load_word_accesses save_word_accesses readWord writeWord localAccesses dataEvents
  data_grants_of_events)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Secp256k1LiftX (ProjectivePoint)

private theorem load_grants (s : Cpu) (src len : Nat) (live : s.ms = none) {a : Authority}
    (read : ∀ off, off ∈ [src, src + 8, src + 16, src + 24] →
      DataPermitted a (readWord (s.regs.get .rsp + BitVec.ofNat 64 off))) :
    DataGrants a (loadCoordinate src len) s := by
  have trace : dataEvents (loadCoordinate src len) s = some
      ([src, src + 8, src + 16, src + 24].map (fun off => readWord (s.regs.get .rsp + BitVec.ofNat 64 off))) := by
    simp only [loadCoordinate, dataEvents, load_word_accesses, Option.bind_some, Option.map_some,
      List.singleton_append, List.map_cons, List.map_nil]
    simp (config := {decide := true}) [load_word_effect, live, Regs.get_set_ne]
  apply data_grants_of_events trace
  intro access occurrence
  obtain ⟨off, hit, rfl⟩ := List.mem_map.mp occurrence
  exact read off hit

private theorem store_grants (s : Cpu) (src : GPR) (dst : Nat) (live : s.ms = none) {a : Authority}
    (write : DataPermitted a (writeWord (s.regs.get .rbp + BitVec.ofNat 64 dst))) :
    DataGrants a (publishWord src dst) s := by
  let moved := step (Crypto.Poly1305.X86_64.move .rax src) s
  let swapped := step ⟨.bswap .q .rax, 3⟩ moved
  have movedLive : moved.ms = none := by
    rw [show moved = _ from Crypto.Poly1305.X86_64.move_effect s .rax src live]
    exact live
  have target : swapped.regs.get .rbp = s.regs.get .rbp := by
    rw [show swapped = _ from bswap_step moved movedLive]
    rw [show moved = _ from Crypto.Poly1305.X86_64.move_effect s .rax src live]
    repeat rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rbp)]
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[writeWord
    (swapped.regs.get .rbp + BitVec.ofNat 64 dst)], save_word_accesses _ _ _ _ _, ?_⟩, trivial⟩
  intro access found
  obtain rfl := List.mem_singleton.mp found
  rw [target]
  exact write

theorem publication_coordinate_grants (s : Cpu) (src dst len : Nat) (live : s.ms = none)
    {a : Authority}
    (read : ∀ off, src ≤ off → off + 8 ≤ src + 32 →
      DataPermitted a (readWord (s.regs.get .rsp + BitVec.ofNat 64 off)))
    (write : ∀ off, dst ≤ off → off + 8 ≤ dst + 32 →
      DataPermitted a (writeWord (s.regs.get .rbp + BitVec.ofNat 64 off))) :
    DataGrants a (publishCoordinate src dst len) s := by
  let t := execute (loadCoordinate src len) s
  let a₁ := execute (publishWord .r11 dst) t
  let b := execute (publishWord .r10 (dst + 8)) a₁
  let c := execute (publishWord .r9 (dst + 16)) b
  have load := load_coordinate_effect s src len live
  have wa := publish_word_effect t .r11 dst load.live
  have wb := publish_word_effect a₁ .r10 (dst + 8) wa.live
  have wc := publish_word_effect b .r9 (dst + 16) wb.live
  have atT : t.regs.get .rbp = s.regs.get .rbp := load.target
  have atA : a₁.regs.get .rbp = s.regs.get .rbp := (wa.registers _ (by decide)).trans atT
  have atB : b.regs.get .rbp = s.regs.get .rbp := (wb.registers _ (by decide)).trans atA
  have atC : c.regs.get .rbp = s.regs.get .rbp := (wc.registers _ (by decide)).trans atB
  have step0 := store_grants t .r11 dst load.live (by rw [atT]; exact write _ (by omega) (by omega))
  have step1 := store_grants a₁ .r10 (dst + 8) wa.live (by rw [atA]; exact write _ (by omega) (by omega))
  have step2 := store_grants b .r9 (dst + 16) wb.live (by rw [atB]; exact write _ (by omega) (by omega))
  have step3 := store_grants c .r8 (dst + 24) wc.live (by rw [atC]; exact write _ (by omega) (by omega))
  unfold publishCoordinate
  simp only [data_grants_append, execute_append]
  refine ⟨⟨⟨⟨load_grants s src len live ?_, step0⟩, step1⟩, step2⟩, step3⟩
  intro off hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl <;> exact read _ (by omega) (by omega)

theorem Entry.publication_data {s t : Cpu} {a : Authority} {point : ProjectivePoint} (h : Entry s a)
    (ret : AffineReturned s t point) : DataGrants a publish t := by
  have read (q : Cpu) (sp : q.regs.get .rsp = s.regs.get .rsp - 216#64)
      (off : Nat) (fits : off + 8 ≤ 216) :
      DataPermitted a (readWord (q.regs.get .rsp + BitVec.ofNat 64 off)) := by
    have address : q.regs.get .rsp + BitVec.ofNat 64 off =
        (stack s).base + BitVec.ofNat 64 (440 + off) := by
      change _ = s.regs.get .rsp - 656#64 + _
      rw [sp, BitVec.ofNat_add]
      bv_omega
    rw [address]
    exact checked_access false h.stackRead.extent h.stackRead.read _ 8 (by change _ ≤ 656; omega)
  have write (q : Cpu) (target : q.regs.get .rbp = s.regs.get .rsi)
      (off : Nat) (fits : off + 8 ≤ 64) :
      DataPermitted a (writeWord (q.regs.get .rbp + BitVec.ofNat 64 off)) := by
    rw [target]
    exact checked_access true h.outputWrite.extent h.outputWrite.write off 8 fits
  let x := execute (publishCoordinate 96 0 5) t
  have effect := publish_coordinate_effect t 96 0 5 ret.live
  have first := publication_coordinate_grants t 96 0 5 ret.live
    (fun off _ fit => read t ret.sp off (by omega)) (fun off _ fit => write t ret.target off (by omega))
  have second := publication_coordinate_grants x 128 32 8 effect.live
    (fun off _ fit => read x (effect.stack.trans ret.sp) off (by omega))
    (fun off _ fit => write x (effect.target.trans ret.target) off fit)
  unfold publish
  simp only [data_grants_append, execute_append]
  exact ⟨⟨first, second⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩

end Discv5.Imported.Secp256k1Decompress.X86_64
