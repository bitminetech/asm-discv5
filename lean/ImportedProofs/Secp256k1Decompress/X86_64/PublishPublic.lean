import ImportedProofs.Secp256k1Decompress.X86_64.Accept

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

open Crypto.Poly1305.X86_64 (dataEvents dataEvents_append readWord writeWord load_word_accesses
  load_word_effect save_word_accesses)

private theorem load_events (s : Cpu) (src len : Nat) (live : s.ms = none) :
    dataEvents (loadCoordinate src len) s = some
      ([src, src + 8, src + 16, src + 24].map (fun off => readWord (s.regs.get .rsp + BitVec.ofNat 64 off))) := by
  simp only [loadCoordinate, dataEvents, load_word_accesses, Option.bind_some, Option.map_some,
    List.singleton_append, List.map_cons, List.map_nil]
  simp (config := {decide := true}) [load_word_effect, live, Regs.get_set_ne]

private theorem store_events (s : Cpu) (src : GPR) (dst : Nat) (live : s.ms = none) :
    dataEvents (publishWord src dst) s = some [writeWord (s.regs.get .rbp + BitVec.ofNat 64 dst)] := by
  let moved := step (move .rax src) s
  let swapped := step ⟨.bswap .q .rax, 3⟩ moved
  have movedLive : moved.ms = none := by
    rw [show moved = _ from move_effect s .rax src live]
    exact live
  have target : swapped.regs.get .rbp = s.regs.get .rbp := by
    rw [show swapped = _ from bswap_step moved movedLive, show moved = _ from move_effect s .rax src live]
    repeat rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rbp)]
  change Crypto.Poly1305.X86_64.localAccesses swapped
    (Crypto.Poly1305.X86_64.saveWord .rbp (BitVec.ofNat 64 dst) .rax 4) = _
  rw [save_word_accesses, target]

private theorem coordinate_events (s : Cpu) (src dst len : Nat) (live : s.ms = none) :
    dataEvents (publishCoordinate src dst len) s = some
      (([src, src + 8, src + 16, src + 24].map (fun off => readWord (s.regs.get .rsp + BitVec.ofNat 64 off))) ++
       ([dst, dst + 8, dst + 16, dst + 24].map (fun off => writeWord (s.regs.get .rbp + BitVec.ofNat 64 off)))) := by
  let t := execute (loadCoordinate src len) s
  let u := execute (publishWord .r11 dst) t
  let v := execute (publishWord .r10 (dst + 8)) u
  let w := execute (publishWord .r9 (dst + 16)) v
  have first := load_coordinate_effect s src len live
  have second := publish_word_effect t .r11 dst first.live
  have third := publish_word_effect u .r10 (dst + 8) second.live
  have fourth := publish_word_effect v .r9 (dst + 16) third.live
  have word₁ := store_events t .r11 dst first.live
  have word₂ := store_events u .r10 (dst + 8) second.live
  have word₃ := store_events v .r9 (dst + 16) third.live
  have word₄ := store_events w .r8 (dst + 24) fourth.live
  have atU : u.regs.get .rbp = t.regs.get .rbp := second.registers _ (by decide)
  have atV : v.regs.get .rbp = u.regs.get .rbp := third.registers _ (by decide)
  have atW : w.regs.get .rbp = v.regs.get .rbp := fourth.registers _ (by decide)
  unfold publishCoordinate
  simp only [dataEvents_append, execute_append]
  change _ = _
  rw [load_events _ _ _ live, show dataEvents _ t = _ from word₁,
    show dataEvents _ u = _ from word₂, show dataEvents _ v = _ from word₃,
    show dataEvents _ w = _ from word₄, atW, atV, atU, show t.regs.get .rbp = _ from first.target]
  simp

private theorem success_events (s : Cpu) : dataEvents [succeed] s = some [] := rfl

attribute [local irreducible] execute publishCoordinate in
set_option maxHeartbeats 6000000 in
private theorem publish_events {s t : Cpu} (sp : s.regs.get .rsp = t.regs.get .rsp)
    (dst : s.regs.get .rbp = t.regs.get .rbp) (liveS : s.ms = none) (liveT : t.ms = none) :
    dataEvents publish s = dataEvents publish t := by
  have x := publish_coordinate_effect s 96 0 5 liveS
  have y := publish_coordinate_effect t 96 0 5 liveT
  unfold publish
  simp only [dataEvents_append, execute_append]
  rw [coordinate_events s 96 0 5 liveS, coordinate_events t 96 0 5 liveT,
    coordinate_events _ 128 32 8 x.live, coordinate_events _ 128 32 8 y.live,
    x.stack, y.stack, x.target, y.target, sp, dst, success_events, success_events]

open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Crypto.P256.PointLoad.X86_64 (local_observations scalar_access)
open Crypto.Poly1305.X86_64 (execute_live_before)

section
set_option maxRecDepth 19500
set_option maxHeartbeats 8500000

-- LiftX uses the same scalar observations. This version checks the decompression image.
private theorem wrapper_access {i : Instr} (supported : (wrapperShape i.op).isSome = true) (s : Cpu) :
    Crypto.P256.PointLoad.X86_64.Image.parent.observes s i = Crypto.Poly1305.X86_64.localAccesses s i :=
  (local_observations (Crypto.Kzg.FrFromBytes.X86_64.wrapper_form supported) s).trans (scalar_access supported)

private theorem operand_access {i : Instr} (supported : (wrapperShape i.op).isSome = true) (s : Cpu) :
    Crypto.Poly1305.X86_64.localAccesses s i = Crypto.X86_64.dataAccesses i s := by
  obtain ⟨op, size⟩ := i
  obtain ⟨⟨shape, form⟩, _⟩ := Option.isSome_iff_exists.mp supported
  change op = shape.op at form
  subst op
  cases shape <;> rfl

private theorem supported_operands {i : Instr} (supported : (wrapperShape i.op).isSome = true) :
    Crypto.X86_64.ScalarLeaf i := by
  obtain ⟨shape, _⟩ := Option.isSome_iff_exists.mp supported
  exact ⟨shape.val, shape.property⟩

private theorem data_defined {off : Nat} {ops : List Instr} (checked : checkPath off ops = true) (s : Cpu) :
    ∃ data, dataEvents ops s = some data := by
  induction ops generalizing off s with
  | nil => exact ⟨[], rfl⟩
  | cons i rest ih =>
    simp only [checkPath, Bool.and_eq_true] at checked
    have supported := checked.1.1.2
    obtain ⟨here, now⟩ := Crypto.X86_64.scalar_accesses_defined i s (supported_operands supported)
    obtain ⟨there, next⟩ := ih checked.2 (step i s)
    exact ⟨here ++ there, by rw [dataEvents, operand_access supported, now, next]; rfl⟩

private theorem checked_parent_public {off : Nat} {ops : List Instr} {s t : Cpu} (checked : checkPath off ops = true) (pc : s.rip = t.rip)
    (liveS : (execute ops s).ms = none) (liveT : (execute ops t).ms = none)
    (data : dataEvents ops s = dataEvents ops t) :
    parentTrace ops s = parentTrace ops t := by
  induction ops generalizing off s t with
  | nil => rfl
  | cons i rest ih =>
    simp only [checkPath, Bool.and_eq_true] at checked
    have supported := checked.1.1.2
    have form := supported_operands supported
    obtain ⟨left, seenS⟩ := Crypto.X86_64.scalar_accesses_defined i s form
    obtain ⟨right, seenT⟩ := Crypto.X86_64.scalar_accesses_defined i t form
    have shapeS := Crypto.X86_64.dataAccesses_forms i s form
    have shapeT := Crypto.X86_64.dataAccesses_forms i t form
    have length : left.length = right.length := by
      rw [seenS] at shapeS
      rw [seenT] at shapeT
      cases casesShape : Crypto.X86_64.accessForms i <;> simp_all
    obtain ⟨backS, tailS⟩ := data_defined checked.2 (step i s)
    obtain ⟨backT, tailT⟩ := data_defined checked.2 (step i t)
    have flattened : left ++ backS = right ++ backT := by
      simpa only [dataEvents, operand_access supported, seenS, seenT, tailS, tailT,
        Option.bind_some, Option.map_some, Option.some.injEq] using data
    obtain ⟨head, after⟩ := List.append_inj flattened length
    have here : (s.rip, i, (Crypto.P256.PointLoad.X86_64.Image.parent.observes s i).getD []) =
        (t.rip, i, (Crypto.P256.PointLoad.X86_64.Image.parent.observes t i).getD []) := by
      rw [wrapper_access supported, wrapper_access supported, operand_access supported, operand_access supported, seenS, seenT, pc, head]
    cases rest with
    | nil => exact congrArg (· :: []) here
    | cons j rest =>
      have beforeS := execute_live_before _ s liveS
      have beforeT := execute_live_before _ t liveT
      have afterS := execute_live_before (j :: rest) (step i s) liveS
      have afterT := execute_live_before (j :: rest) (step i t) liveT
      have straight : Crypto.X86_64.linear i = true := by simpa using checked.1.2
      have next : (step i s).rip = (step i t).rip := by
        rw [Crypto.X86_64.linear_pc form beforeS afterS straight, Crypto.X86_64.linear_pc form beforeT afterT straight, pc]
      exact congrArg₂ List.cons here (ih checked.2 next liveS liveT (by rw [tailS, tailT, after]))

end

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem publish_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (dst : s.regs.get .rbp = t.regs.get .rbp) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace publish s = parentTrace publish t := by
  exact checked_parent_public publish_checked pc (publish_effect s liveS).live
    (publish_effect t liveT).live (publish_events sp dst liveS liveT)

end Discv5.Imported.Secp256k1Decompress.X86_64
