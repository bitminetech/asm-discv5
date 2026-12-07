import Proofs.Discv5ItemUIntRISCV64Execute

set_option linter.unusedSimpArgs false

namespace Discv5.ItemUInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView virtualMemory)

theorem Retires.trans {base : Address} {a b c : Machine} {xs ys : List Access}
    (first : Retires base a xs b) (second : Retires base b ys c) :
    Retires base a (xs ++ ys) c := by
  induction first with
  | done => exact second
  | next site inImage pc fetched decoded retired kept tail ih =>
    exact .next site inImage pc fetched decoded retired kept (ih second)

theorem Retires.keeps {base : Address} {a b : Machine} {xs : List Access}
    (run : Retires base a xs b) : Kept a b := by
  induction run with
  | done => exact .refl _
  | next _ _ _ _ _ _ kept _ ih => exact kept.trans ih

def advance (s : Machine) (next : Address) (r : Register) (value : RegisterType r) : Machine :=
  put (put (put s .nextPC next) r value) .PC next

theorem advance_frame (s : Machine) (next : Address) (r : Register) (value : RegisterType r)
    (allowed : WritableRegister r = true) : Kept s (advance s next r value) :=
  (update_keeps s .nextPC next rfl).trans
    ((update_keeps _ r value allowed).trans (update_keeps _ .PC next rfl))

theorem advance_pc (s : Machine) (next : Address) (r : Register) (value : RegisterType r) :
    (advance s next r value).regs.get? .PC = some next := read_put _ _ _

theorem advance_written (s : Machine) (next : Address) (r : Register) (value : RegisterType r)
    (notPC : r ≠ .PC) : (advance s next r value).regs.get? r = some value := by
  unfold advance
  rw [read_put_other _ _ _ _ notPC, read_put]

theorem advance_other (s : Machine) (next : Address) (r q : Register) (value : RegisterType r)
    (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) (other : q ≠ r) :
    (advance s next r value).regs.get? q = s.regs.get? q := by
  unfold advance
  rw [read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ other, read_put_other _ _ _ _ notNext]

def branched (s : Machine) (fall target : Address) (take : Bool) : Machine :=
  if take then put (put (put s .nextPC fall) .nextPC target) .PC target
  else put (put s .nextPC fall) .PC fall

theorem branch_frame (s : Machine) (fall target : Address) (take : Bool) :
    Kept s (branched s fall target take) := by
  cases take
  · exact (update_keeps s .nextPC fall rfl).trans (update_keeps _ .PC fall rfl)
  · exact (update_keeps s .nextPC fall rfl).trans
      ((update_keeps _ .nextPC target rfl).trans (update_keeps _ .PC target rfl))

theorem branch_pc (s : Machine) (fall target : Address) (take : Bool) :
    (branched s fall target take).regs.get? .PC = some (if take then target else fall) := by
  cases take <;> exact read_put _ _ _

theorem branch_other (s : Machine) (fall target : Address) (take : Bool) (q : Register)
    (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) :
    (branched s fall target take).regs.get? q = s.regs.get? q := by
  cases take <;> simp [branched, read_put_other, notPC, notNext]

private theorem record {layout : Placement} {initial before after : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial before)
    (index : Fin 26) (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt index).offset))
    {access : Access} (obs : observe (base + BitVec.ofNat 64 (siteAt index).offset) (siteAt index) before = access)
    (retired : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run before =
      .ok true after) (kept : Kept before after) :
    Retires base before [access] after := by
  have member := site_member index
  obtain ⟨compressed, pads⟩ := entry.fetch.profile before env
  have loaded : CodeLoaded layout base before := by
    unfold CodeLoaded virtualMemory
    rw [env.memory]
    exact entry.loaded
  rw [← obs]
  exact .next _ member pc (actual_fetch entry.fetch member env loaded pc)
    (decoded_with_extensions before compressed pads member) retired kept (.done _)

private theorem linear {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (index : Fin 26) (next : Address) (r : Register) (value : RegisterType r)
    (allowed : WritableRegister r = true) (notNext : .nextPC ≠ r)
    (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt index).offset))
    (increment : base + BitVec.ofNat 64 (siteAt index).offset +
      BitVec.ofNat 64 (siteAt index).encoding.width = next)
    (access : Option (Address × Nat))
    (observed : (observe (base + BitVec.ofNat 64 (siteAt index).offset) (siteAt index) s).read = access)
    (execute : (executeScalar (siteAt index).scalar).run (put s .nextPC next) =
      .ok (.Retire_Success ()) (put (put s .nextPC next) r value)) :
    Retires base s [event base index access] (advance s next r value) := by
  have one : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run s =
      .ok true (advance s next r value) :=
    retire_site (site_member index) _ next atPC (increment ▸ execute)
      ((read_put_other _ _ _ _ notNext).trans (read_put _ _ _))
  refine record entry env index atPC ?_ one (advance_frame s next r value allowed)
  simp only [event, observe] at observed ⊢
  rw [observed]

private theorem branch_step {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (index : Fin 26) (fall target : Address) (take : Bool)
    (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt index).offset))
    (increment : base + BitVec.ofNat 64 (siteAt index).offset +
      BitVec.ofNat 64 (siteAt index).encoding.width = fall)
    (obs : (observe (base + BitVec.ofNat 64 (siteAt index).offset) (siteAt index) s).read = none)
    (execute : (executeScalar (siteAt index).scalar).run (put s .nextPC fall) =
      .ok (.Retire_Success ()) (if take then put (put s .nextPC fall) .nextPC target else put s .nextPC fall)) :
    Retires base s [event base index] (branched s fall target take) := by
  have one : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run s =
      .ok true (branched s fall target take) := by
    cases take with
    | false => exact retire_site (site_member index) _ fall atPC (increment ▸ execute) (read_put _ _ _)
    | true => exact retire_site (site_member index) _ target atPC (increment ▸ execute) (read_put _ _ _)
  refine record entry env index atPC ?_ one (branch_frame s fall target take)
  simp only [event, observe] at obs ⊢
  rw [obs]

private theorem add_offset (base : Address) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem code_even {layout : Placement} {initial : Machine} {base : Address}
    (entry : Entry layout initial base) (off : Nat) (small : off < 80) (even : off % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 off) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have valid := entry.fetch.codeExtent
  change base.toNat + 80 ≤ 2^64 at valid
  have aligned := entry.fetch.codeAligned
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + off < 2^64 by omega)]
  omega

private theorem before_kept {initial s : Machine} (env : Kept initial s) (next : Address) :
    Kept initial (put s .nextPC next) := env.trans (update_keeps s .nextPC next rfl)

private theorem same_view {layout : Placement} {initial s : Machine} (env : Kept initial s) :
    codeView layout s = codeView layout initial := by
  unfold codeView virtualMemory
  rw [env.memory]

private theorem data_protocol {layout : Placement} {initial s : Machine} {base a : Address}
    {width : Nat} (entry : Entry layout initial base) (env : Kept initial s)
    (grant : DataGranted layout initial a width) :
    ∃ status : Address, ∃ mode : SATPMode,
      s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      s.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run s = .ok mode s ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s ∧
      OrdinaryRead (codeView layout initial) s a width (.Load .Data) := by
  obtain ⟨status, mode, atStatus, mp, satp⟩ := entry.dataProfile s env
  have ram := entry.dataRAM s env a width grant
  rw [same_view env] at ram
  exact ⟨status, mode, atStatus, mp, (env.protectedRegisters .cur_privilege rfl).trans entry.user,
    satp, entry.addressUnmasked s env a width grant, ram⟩

private theorem item_aligned {layout : Placement} {initial : Machine} {base : Address}
    (entry : Entry layout initial base) (live : item initial ≠ 0#64) (off : Nat)
    (small : off + 8 ≤ 24) (even : off % 8 = 0) :
    ((item initial) + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have valid := entry.itemExtent live
  change (item initial).toNat + 24 ≤ 2^64 at valid
  have aligned := entry.itemAligned live
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega),
    Nat.mod_eq_of_lt (show (item initial).toNat + off < 2^64 by omega)]
  omega

theorem step_take_item {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (b : Address)
    (pc : s.regs.get? .PC = some (base + 0#64))
    (hb : s.regs.get? .x11 = some b)
    : Retires base s [event base 0] (advance s (base + 2#64) .x12 (b)) := by
  apply linear entry env 0 _ .x12 _ rfl (by decide) pc (add_offset base 0 2) none rfl
  exact run_take_item _ b (read_put_other _ _ _ _ (show Register.x11 ≠ .nextPC by decide) |>.trans hb)

theorem step_clear_status {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 2#64))
    : Retires base s [event base 1] (advance s (base + 4#64) .x11 (0#64)) := by
  apply linear entry env 1 _ .x11 _ rfl (by decide) pc (add_offset base 2 2) none rfl
  exact run_clear_status _

theorem step_kind_tag {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 10#64))
    : Retires base s [event base 4] (advance s (base + 12#64) .x17 (1#64)) := by
  apply linear entry env 4 _ .x17 _ rfl (by decide) pc (add_offset base 10 2) none rfl
  exact run_kind_tag _

theorem step_limit {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 20#64))
    : Retires base s [event base 7] (advance s (base + 22#64) .x17 (8#64)) := by
  apply linear entry env 7 _ .x17 _ rfl (by decide) pc (add_offset base 20 2) none rfl
  exact run_limit _

theorem step_upper {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 30#64))
    : Retires base s [event base 10] (advance s (base + 32#64) .x17 (8192#64)) := by
  apply linear entry env 10 _ .x17 _ rfl (by decide) pc (add_offset base 30 2) none rfl
  exact run_upper _

theorem step_lower {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (a : Address)
    (pc : s.regs.get? .PC = some (base + 32#64))
    (ha : s.regs.get? .x17 = some a)
    : Retires base s [event base 11] (advance s (base + 36#64) .x17 (a + 1216#64)) := by
  apply linear entry env 11 _ .x17 _ rfl (by decide) pc (add_offset base 32 4) none rfl
  exact run_lower _ a (read_put_other _ _ _ _ (show Register.x17 ≠ .nextPC by decide) |>.trans ha)

theorem step_scratch_add {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (a b : Address)
    (pc : s.regs.get? .PC = some (base + 36#64))
    (ha : s.regs.get? .x10 = some a)
    (hb : s.regs.get? .x17 = some b)
    : Retires base s [event base 12] (advance s (base + 40#64) .x28 (a + b)) := by
  apply linear entry env 12 _ .x28 _ rfl (by decide) pc (add_offset base 36 4) none rfl
  exact run_scratch_add _ a b (read_put_other _ _ _ _ (show Register.x10 ≠ .nextPC by decide) |>.trans ha) (read_put_other _ _ _ _ (show Register.x17 ≠ .nextPC by decide) |>.trans hb)

theorem step_payload_add {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (a b : Address)
    (pc : s.regs.get? .PC = some (base + 40#64))
    (ha : s.regs.get? .x28 = some a)
    (hb : s.regs.get? .x7 = some b)
    : Retires base s [event base 13] (advance s (base + 42#64) .x28 (a + b)) := by
  apply linear entry env 13 _ .x28 _ rfl (by decide) pc (add_offset base 40 2) none rfl
  exact run_payload_add _ a b (read_put_other _ _ _ _ (show Register.x28 ≠ .nextPC by decide) |>.trans ha) (read_put_other _ _ _ _ (show Register.x7 ≠ .nextPC by decide) |>.trans hb)

theorem step_clear_value {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 42#64))
    : Retires base s [event base 14] (advance s (base + 44#64) .x10 (0#64)) := by
  apply linear entry env 14 _ .x10 _ rfl (by decide) pc (add_offset base 42 2) none rfl
  exact run_clear_value _

theorem step_shift {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (a : Address)
    (pc : s.regs.get? .PC = some (base + 60#64))
    (ha : s.regs.get? .x10 = some a)
    : Retires base s [event base 19] (advance s (base + 62#64) .x10 (a <<< 8)) := by
  apply linear entry env 19 _ .x10 _ rfl (by decide) pc (add_offset base 60 2) none rfl
  exact run_shift _ a (read_put_other _ _ _ _ (show Register.x10 ≠ .nextPC by decide) |>.trans ha)

theorem step_merge {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (a b : Address)
    (pc : s.regs.get? .PC = some (base + 62#64))
    (ha : s.regs.get? .x10 = some a)
    (hb : s.regs.get? .x29 = some b)
    : Retires base s [event base 20] (advance s (base + 66#64) .x10 (a ||| b)) := by
  apply linear entry env 20 _ .x10 _ rfl (by decide) pc (add_offset base 62 4) none rfl
  exact run_merge _ a b (read_put_other _ _ _ _ (show Register.x10 ≠ .nextPC by decide) |>.trans ha) (read_put_other _ _ _ _ (show Register.x29 ≠ .nextPC by decide) |>.trans hb)

theorem step_increment {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (a : Address)
    (pc : s.regs.get? .PC = some (base + 66#64))
    (ha : s.regs.get? .x28 = some a)
    : Retires base s [event base 21] (advance s (base + 68#64) .x28 (a + 1#64)) := by
  apply linear entry env 21 _ .x28 _ rfl (by decide) pc (add_offset base 66 2) none rfl
  exact run_increment _ a (read_put_other _ _ _ _ (show Register.x28 ≠ .nextPC by decide) |>.trans ha)

theorem step_decrement {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (a : Address)
    (pc : s.regs.get? .PC = some (base + 68#64))
    (ha : s.regs.get? .x6 = some a)
    : Retires base s [event base 22] (advance s (base + 70#64) .x6 (a - 1#64)) := by
  apply linear entry env 22 _ .x6 _ rfl (by decide) pc (add_offset base 68 2) none rfl
  exact run_decrement _ a (read_put_other _ _ _ _ (show Register.x6 ≠ .nextPC by decide) |>.trans ha)

theorem step_success {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 74#64))
    : Retires base s [event base 24] (advance s (base + 76#64) .x11 (1#64)) := by
  apply linear entry env 24 _ .x11 _ rfl (by decide) pc (add_offset base 74 2) none rfl
  exact run_success _

theorem step_load_kind {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 6#64))
    (ptr : s.regs.get? .x12 = some (item initial))
    (live : item initial ≠ 0#64) :
    Retires base s [event base 3 (some (item initial, 8))]
      (advance s (base + 10#64) .x5 (mappedBytes (codeView layout initial) (item initial) 8)) := by
  have env' := before_kept env (base + 10#64)
  obtain ⟨status, mode, atStatus, mp, user, satp, unmasked, loan⟩ := data_protocol entry env' (DataGranted.kind live)
  apply linear entry env 3 _ .x5 _ rfl (by decide) pc (add_offset base 6 4)
  · change some (((s.regs.get? .x12).getD 0) + 0#64, 8) = _
    rw [ptr]
    simp [BitVec.add_zero]
  · exact run_load_kind mode (read_put_other _ _ _ _ (show Register.x12 ≠ .nextPC by decide) |>.trans ptr)
      (BitVec.add_zero _) (entry.itemAligned live)
      unmasked atStatus mp user satp loan

theorem step_load_length {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 16#64))
    (ptr : s.regs.get? .x12 = some (item initial))
    (live : item initial ≠ 0#64) (bytes : kind layout initial = 1#64) :
    Retires base s [event base 6 (some (item initial + 16#64, 8))]
      (advance s (base + 20#64) .x6 (mappedBytes (codeView layout initial) (item initial + 16#64) 8)) := by
  have env' := before_kept env (base + 20#64)
  obtain ⟨status, mode, atStatus, mp, user, satp, unmasked, loan⟩ := data_protocol entry env' (DataGranted.length live bytes)
  apply linear entry env 6 _ .x6 _ rfl (by decide) pc (add_offset base 16 4)
  · change some (((s.regs.get? .x12).getD 0) + 16#64, 8) = _
    rw [ptr]
    rfl
  · exact run_load_length mode (read_put_other _ _ _ _ (show Register.x12 ≠ .nextPC by decide) |>.trans ptr)
      rfl (item_aligned entry live 16 (by decide) (by decide))
      unmasked atStatus mp user satp loan

theorem step_load_offset {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 26#64))
    (ptr : s.regs.get? .x12 = some (item initial))
    (parsed : parsedBytes layout initial) :
    Retires base s [event base 9 (some (item initial + 8#64, 8))]
      (advance s (base + 30#64) .x7 (mappedBytes (codeView layout initial) (item initial + 8#64) 8)) := by
  have env' := before_kept env (base + 30#64)
  obtain ⟨status, mode, atStatus, mp, user, satp, unmasked, loan⟩ := data_protocol entry env' (DataGranted.offset parsed)
  apply linear entry env 9 _ .x7 _ rfl (by decide) pc (add_offset base 26 4)
  · change some (((s.regs.get? .x12).getD 0) + 8#64, 8) = _
    rw [ptr]
    rfl
  · exact run_load_offset mode (read_put_other _ _ _ _ (show Register.x12 ≠ .nextPC by decide) |>.trans ptr)
      rfl (item_aligned entry parsed.1 8 (by decide) (by decide))
      unmasked atStatus mp user satp loan

theorem step_load_byte {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (address : Address)
    (pc : s.regs.get? .PC = some (base + 48#64))
    (ptr : s.regs.get? .x28 = some (address))
    (grant : DataGranted layout initial address 1) :
    Retires base s [event base 16 (some (address, 1))]
      (advance s (base + 52#64) .x29 (((codeView layout initial).byteAt (address)).zeroExtend 64)) := by
  have env' := before_kept env (base + 52#64)
  obtain ⟨status, mode, atStatus, mp, user, satp, unmasked, loan⟩ := data_protocol entry env' (grant)
  apply linear entry env 16 _ .x29 _ rfl (by decide) pc (add_offset base 48 4)
  · change some (((s.regs.get? .x28).getD 0), 1) = _
    rw [ptr]
    rfl
  · exact run_load_byte mode (read_put_other _ _ _ _ (show Register.x28 ≠ .nextPC by decide) |>.trans ptr)
      (BitVec.add_zero _) unmasked atStatus mp user satp loan

theorem step_load_loop_byte {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (address : Address)
    (pc : s.regs.get? .PC = some (base + 56#64))
    (ptr : s.regs.get? .x28 = some (address))
    (grant : DataGranted layout initial address 1) :
    Retires base s [event base 18 (some (address, 1))]
      (advance s (base + 60#64) .x29 (((codeView layout initial).byteAt (address)).zeroExtend 64)) := by
  have env' := before_kept env (base + 60#64)
  obtain ⟨status, mode, atStatus, mp, user, satp, unmasked, loan⟩ := data_protocol entry env' (grant)
  apply linear entry env 18 _ .x29 _ rfl (by decide) pc (add_offset base 56 4)
  · change some (((s.regs.get? .x28).getD 0), 1) = _
    rw [ptr]
    rfl
  · exact run_load_byte mode (read_put_other _ _ _ _ (show Register.x28 ≠ .nextPC by decide) |>.trans ptr)
      (BitVec.add_zero _) unmasked atStatus mp user satp loan

theorem step_missing {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (a : Address)
    (pc : s.regs.get? .PC = some (base + 4#64))
    (ha : s.regs.get? .x12 = some a) :
    Retires base s [event base 2] (branched s (base + 6#64) (base + 76#64) (decide (a = 0#64))) := by
  let before := put s .nextPC (base + 6#64)
  have env' := before_kept env (base + 6#64)
  have target : base + 4#64 + sign_extend (m := 64) (72 : BitVec 13) = base + 76#64 := by
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (base + 4#64 + sign_extend (m := 64) (72 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    exact code_even entry 76 (by decide) (by decide)
  have run := run_missing before (base + 4#64) a 72
    ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans pc)
    (read_put_other _ _ _ _ (show Register.x12 ≠ .nextPC by decide) |>.trans ha)  aligned (entry.fetch.profile before env').1
  rw [target] at run
  apply branch_step entry env 2 _ _ _ pc (add_offset base 4 2) rfl
  simpa only [Bool.decide_coe, decide_eq_true_eq] using run

theorem step_kind_reject {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (a b : Address)
    (pc : s.regs.get? .PC = some (base + 12#64))
    (ha : s.regs.get? .x5 = some a) (hb : s.regs.get? .x17 = some b) :
    Retires base s [event base 5] (branched s (base + 16#64) (base + 76#64) (decide (a ≠ b))) := by
  let before := put s .nextPC (base + 16#64)
  have env' := before_kept env (base + 16#64)
  have target : base + 12#64 + sign_extend (m := 64) (64 : BitVec 13) = base + 76#64 := by
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (base + 12#64 + sign_extend (m := 64) (64 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    exact code_even entry 76 (by decide) (by decide)
  have run := run_kind_reject before (base + 12#64) a b 64
    ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans pc)
    (read_put_other _ _ _ _ (show Register.x5 ≠ .nextPC by decide) |>.trans ha) (read_put_other _ _ _ _ (show Register.x17 ≠ .nextPC by decide) |>.trans hb) aligned (entry.fetch.profile before env').1
  rw [target] at run
  apply branch_step entry env 5 _ _ _ pc (add_offset base 12 4) rfl
  simpa only [Bool.decide_coe, decide_eq_true_eq] using run

theorem step_size_reject {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (a b : Address)
    (pc : s.regs.get? .PC = some (base + 22#64))
    (ha : s.regs.get? .x17 = some a) (hb : s.regs.get? .x6 = some b) :
    Retires base s [event base 8] (branched s (base + 26#64) (base + 76#64) (decide (a.toNat < b.toNat))) := by
  let before := put s .nextPC (base + 26#64)
  have env' := before_kept env (base + 26#64)
  have target : base + 22#64 + sign_extend (m := 64) (54 : BitVec 13) = base + 76#64 := by
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (base + 22#64 + sign_extend (m := 64) (54 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    exact code_even entry 76 (by decide) (by decide)
  have run := run_size_reject before (base + 22#64) a b 54
    ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans pc)
    (read_put_other _ _ _ _ (show Register.x17 ≠ .nextPC by decide) |>.trans ha) (read_put_other _ _ _ _ (show Register.x6 ≠ .nextPC by decide) |>.trans hb) aligned (entry.fetch.profile before env').1
  rw [target] at run
  apply branch_step entry env 8 _ _ _ pc (add_offset base 22 4) rfl
  simpa only [Bool.decide_coe, decide_eq_true_eq] using run

theorem step_empty {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (a : Address)
    (pc : s.regs.get? .PC = some (base + 44#64))
    (ha : s.regs.get? .x6 = some a) :
    Retires base s [event base 15] (branched s (base + 48#64) (base + 74#64) (decide (a = 0#64))) := by
  let before := put s .nextPC (base + 48#64)
  have env' := before_kept env (base + 48#64)
  have target : base + 44#64 + sign_extend (m := 64) (30 : BitVec 13) = base + 74#64 := by
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (base + 44#64 + sign_extend (m := 64) (30 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    exact code_even entry 74 (by decide) (by decide)
  have run := run_empty before (base + 44#64) a 30
    ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans pc)
    (read_put_other _ _ _ _ (show Register.x6 ≠ .nextPC by decide) |>.trans ha)  aligned (entry.fetch.profile before env').1
  rw [target] at run
  apply branch_step entry env 15 _ _ _ pc (add_offset base 44 4) rfl
  simpa only [Bool.decide_coe, decide_eq_true_eq] using run

theorem step_zero_byte {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (a : Address)
    (pc : s.regs.get? .PC = some (base + 52#64))
    (ha : s.regs.get? .x29 = some a) :
    Retires base s [event base 17] (branched s (base + 56#64) (base + 76#64) (decide (a = 0#64))) := by
  let before := put s .nextPC (base + 56#64)
  have env' := before_kept env (base + 56#64)
  have target : base + 52#64 + sign_extend (m := 64) (24 : BitVec 13) = base + 76#64 := by
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (base + 52#64 + sign_extend (m := 64) (24 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    exact code_even entry 76 (by decide) (by decide)
  have run := run_zero_byte before (base + 52#64) a 24
    ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans pc)
    (read_put_other _ _ _ _ (show Register.x29 ≠ .nextPC by decide) |>.trans ha)  aligned (entry.fetch.profile before env').1
  rw [target] at run
  apply branch_step entry env 17 _ _ _ pc (add_offset base 52 4) rfl
  simpa only [Bool.decide_coe, decide_eq_true_eq] using run

theorem step_repeat {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s) (a : Address)
    (pc : s.regs.get? .PC = some (base + 70#64))
    (ha : s.regs.get? .x6 = some a) :
    Retires base s [event base 23] (branched s (base + 74#64) (base + 56#64) (decide (a ≠ 0#64))) := by
  let before := put s .nextPC (base + 74#64)
  have env' := before_kept env (base + 74#64)
  have target : base + 70#64 + sign_extend (m := 64) ((-14) : BitVec 13) = base + 56#64 := by
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (base + 70#64 + sign_extend (m := 64) ((-14) : BitVec 13)) 0 = 0#1 := by
    rw [target]
    exact code_even entry 56 (by decide) (by decide)
  have run := run_repeat before (base + 70#64) a (-14)
    ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans pc)
    (read_put_other _ _ _ _ (show Register.x6 ≠ .nextPC by decide) |>.trans ha)  aligned (entry.fetch.profile before env').1
  rw [target] at run
  apply branch_step entry env 23 _ _ _ pc (add_offset base 70 4) rfl
  simpa only [Bool.decide_coe, decide_eq_true_eq] using run

theorem step_return {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 76#64)) :
    Retires base s [event base 25] (branched s (base + 78#64) (link initial) true) := by
  let before := put s .nextPC (base + 78#64)
  have env' := before_kept env (base + 78#64)
  obtain ⟨compressed, pads⟩ := entry.fetch.profile before env'
  have linkReg := (env'.protectedRegisters .x1 rfl).trans entry.linkValue
  apply branch_step entry env 25 _ _ true pc (add_offset base 76 2) rfl
  exact run_link_return before _ _ linkReg (read_put _ _ _) (halfword_aligned_of_toNat _ entry.linkAligned)
    compressed pads

end Discv5.ItemUInt.RISCV64
