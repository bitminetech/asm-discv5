import ImportedProofs.Secp256k1Verify.X86_64.PrepareEffects
import ImportedProofs.Secp256k1Verify.X86_64.PointGeometry

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted data_grants_append localAccesses execute_append)
open Crypto.P256.ModPow.X86_64 (CopyAccess checked_access copy_grants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

private theorem stack_word {s u : Cpu} {a : Authority} (h : Entry s a)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64) (off : Nat) (space : off + 8 ≤ 888) :
    DataPermitted a ⟨true, u.regs.get .rsp + BitVec.ofNat 64 off, 8⟩ := by
  have loc : u.regs.get .rsp + BitVec.ofNat 64 off = (stack s).base + BitVec.ofNat 64 (920 + off) := by
    rw [sp, BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 1
    change s.regs.get .rsp - 888#64 = s.regs.get .rsp - 1808#64 + 920#64
    bv_omega
  rw [loc]
  exact checked_access true h.stackWrite.extent h.stackWrite.write (920 + off) 8
    (by change 920 + off + 8 ≤ 1808; omega)

private theorem init_word_grant {s u : Cpu} {a : Authority} (h : Entry s a)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64) (word : Val) (off : Nat)
    (space : off + 8 ≤ 888) :
    DataGrants a [storeImmediate word (BitVec.ofNat 64 off)] u := by
  refine ⟨⟨[⟨true, u.regs.get .rsp + BitVec.ofNat 64 off, 8⟩], ?_, ?_⟩, trivial⟩
  · simp [localAccesses, storeImmediate, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
  · intro event seen
    rw [List.mem_singleton.mp seen]
    exact stack_word h sp off space

private theorem immediate_keeps {u : Cpu} (live : u.ms = none) (word off : Val) :
    (step (storeImmediate word off) u).regs = u.regs ∧ (step (storeImmediate word off) u).ms = none := by
  simp [storeImmediate, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset]

theorem Entry.initialize_grants {s u : Cpu} {a : Authority} (h : Entry s a)
    (live : u.ms = none) (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64) :
    DataGrants a initializeScalarOne u := by
  let t := step (storeImmediate 1 0x300) u
  let v := step (storeImmediate 0 0x308) t
  let w := step (storeImmediate 0 0x310) v
  have ht := immediate_keeps live 1 0x300
  have hv := immediate_keeps ht.2 0 0x308
  have hw := immediate_keeps hv.2 0 0x310
  have tsp : t.regs.get .rsp = s.regs.get .rsp - 888#64 := (congrArg (·.get .rsp) ht.1).trans sp
  have vsp : v.regs.get .rsp = s.regs.get .rsp - 888#64 := (congrArg (·.get .rsp) hv.1).trans tsp
  have wsp : w.regs.get .rsp = s.regs.get .rsp - 888#64 := (congrArg (·.get .rsp) hw.1).trans vsp
  exact ⟨(init_word_grant h sp 1 0x300 (by decide)).1, (init_word_grant h tsp 0 0x308 (by decide)).1,
    (init_word_grant h vsp 0 0x310 (by decide)).1, (init_word_grant h wsp 0 0x318 (by decide)).1, trivial⟩

theorem Entry.image_copy_grants {s u : Cpu} {a : Authority} (h : Entry s a)
    (src : GPR) (imageOff fromOff toOff n : Nat) (loads stores : Nat → Nat)
    (live : u.ms = none) (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64)
    (source : u.regs.get src = s.rip + BitVec.ofNat 64 imageOff) (kept : src ≠ .rax)
    (sourceFit : imageOff + fromOff + 8*n ≤ 0x1998)
    (targetFit : toOff + 8*n ≤ 888) :
    DataGrants a (Crypto.X25519.Invert.X86_64.copyPrefix src .rsp fromOff toOff loads stores n) u := by
  apply copy_grants u src .rsp fromOff toOff loads stores n live kept (by decide)
  constructor
  · intro i hi
    rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact checked_access false h.image.extent h.image.read (imageOff + (fromOff + 8*i)) 8
      (by change imageOff + (fromOff + 8*i) + 8 ≤ 0x1998; omega)
  · intro i hi
    exact stack_word h sp (toOff + 8*i) (by omega)

theorem Entry.image_copy_separate {s u : Cpu} {a : Authority} (h : Entry s a)
    (src : GPR) (imageOff fromOff toOff n : Nat)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64)
    (source : u.regs.get src = s.rip + BitVec.ofNat 64 imageOff)
    (sourceFit : imageOff + fromOff + 8*n ≤ 0x1998)
    (targetFit : toOff + 8*n ≤ 888) :
    ∀ i < n, ∀ j : Fin 8, 8*n ≤
      ((u.regs.get src + BitVec.ofNat 64 (fromOff + 8*i) + BitVec.ofNat 64 j.val) -
        (u.regs.get .rsp + BitVec.ofNat 64 toOff)).toNat := by
  intro i hi j
  let dest := pointSlot s toOff (8*n)
  have fit : 920 + toOff + 8*n ≤ (stack s).bytes := by change _ ≤ 1808; omega
  rw [sp, ← point_slot_base s toOff (8*n)]
  apply caller_outside_delta dest (regionSlice_valid _ _ _ h.stackRead.extent fit)
  intro hit
  apply h.stackCode _ ⟨regionSlice_inside _ _ _ h.stackRead.extent fit _ hit, ?_⟩
  rw [source, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ h.image.extent _
    (by change imageOff + (fromOff + 8*i + j.val) < 0x1998; have := j.isLt; omega)

theorem Entry.radix_replay {s u : Cpu} {a : Authority} (h : Entry s a)
    (pc : u.rip = s.rip + 0x1b6#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64)
    (source : u.regs.get .r15 = s.rip + 0x1830#64) (text : loaded instructions s.rip u) :
    LinkedReplay (family s.rip) a u (parentTrace copyRadixSquare u) (execute copyRadixSquare u) ∧
      Crypto.X25519.Invert.X86_64.CopyResult u (execute copyRadixSquare u) .r15 .rsp 0x48 0x320 4 := by
  let code := h.executable .verify
  have grants := h.image_copy_grants .r15 0x1830 0x48 0x320 4 (fun _ => 4) (fun _ => 8)
    live sp source (by decide) (by decide) (by decide)
  have separate := h.image_copy_separate .r15 0x1830 0x48 0x320 4 sp source (by decide) (by decide)
  have effect := Crypto.X25519.Invert.X86_64.copy_prefix u .r15 .rsp 0x48 0x320
    (fun _ => 4) (fun _ => 8) 4 live (by decide) (by decide) separate
  rw [← radix_copy_definition] at grants effect
  exact ⟨path_replay preparation_sites.2.1 pc text ⟨code.code, code.separate⟩ grants effect.live, effect⟩

private theorem Entry.address_copy_replay {s u : Cpu} {a : Authority} (h : Entry s a)
    (codeOff imageOff disp fromOff toOff n : Nat) (loads stores : Nat → Nat)
    (displacement : codeOff + 7 + disp = imageOff)
    (sourceFit : imageOff + fromOff + 8*n ≤ 0x1998) (targetFit : toOff + 8*n ≤ 888)
    (pc : u.rip = s.rip + BitVec.ofNat 64 codeOff) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64)
    (text : loaded instructions s.rip u)
    (checked : checkPath codeOff ([globalAddress (BitVec.ofNat 64 disp)] ++
      Crypto.X25519.Invert.X86_64.copyPrefix .rdx .rsp fromOff toOff loads stores n) = true) :
    let t := step (globalAddress (BitVec.ofNat 64 disp)) u
    let path := [globalAddress (BitVec.ofNat 64 disp)] ++
      Crypto.X25519.Invert.X86_64.copyPrefix .rdx .rsp fromOff toOff loads stores n
    LinkedReplay (family s.rip) a u (parentTrace path u) (execute path u) ∧
      Crypto.X25519.Invert.X86_64.CopyResult t (execute path u) .rdx .rsp fromOff toOff n := by
  dsimp only
  let t := step (globalAddress (BitVec.ofNat 64 disp)) u
  let tail := Crypto.X25519.Invert.X86_64.copyPrefix .rdx .rsp fromOff toOff loads stores n
  let path := [globalAddress (BitVec.ofNat 64 disp)] ++ tail
  have effect := global_address_effect u (BitVec.ofNat 64 disp) live
  have tlive : t.ms = none := (congrArg Cpu.ms effect).trans live
  have tsp : t.regs.get .rsp = s.regs.get .rsp - 888#64 := by
    rw [show t = _ from effect, Regs.get_set_ne _ _ _ _ (by decide), sp]
  have src : t.regs.get .rdx = s.rip + BitVec.ofNat 64 imageOff := by
    rw [show t = _ from effect, Regs.get_set_same, pc]
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using
      congrArg (fun off => s.rip + BitVec.ofNat 64 off) displacement
  have grants := h.image_copy_grants .rdx imageOff fromOff toOff n loads stores
    tlive tsp src (by decide) sourceFit targetFit
  have separate := h.image_copy_separate .rdx imageOff fromOff toOff n tsp src sourceFit targetFit
  have copied := Crypto.X25519.Invert.X86_64.copy_prefix t .rdx .rsp fromOff toOff loads stores n
    tlive (by decide) (by decide) separate
  have whole : DataGrants a path u := by
    unfold path
    rw [data_grants_append]
    exact ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, grants⟩
  have same : execute path u = execute tail t := by
    unfold path
    rw [execute_append]
    rfl
  have finished : (execute path u).ms = none := (congrArg Cpu.ms same).trans copied.live
  let root := h.executable .verify
  exact ⟨path_replay checked pc text ⟨root.code, root.separate⟩ whole finished, same.symm ▸ copied⟩

theorem Entry.coordinates_replay {s u : Cpu} {a : Authority} (h : Entry s a)
    (pc : u.rip = s.rip + 0x1e6#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64) (text : loaded instructions s.rip u) :
    LinkedReplay (family s.rip) a u (parentTrace copyGeneratorCoordinates u) (execute copyGeneratorCoordinates u) ∧
      Crypto.X25519.Invert.X86_64.CopyResult (step (globalAddress 0x16ab) u)
        (execute copyGeneratorCoordinates u) .rdx .rsp 0 0x60 8 := by
  rw [coordinates_copy_definition]
  exact h.address_copy_replay 0x1e6 0x1898 0x16ab 0 0x60 8
    (fun i => if i = 0 then 3 else 4) (fun i => if i < 4 then 5 else 8)
    (by decide) (by decide) (by decide) pc live sp text (coordinates_copy_definition ▸ preparation_sites.2.2.1)

theorem Entry.height_replay {s u : Cpu} {a : Authority} (h : Entry s a)
    (pc : u.rip = s.rip + 0x240#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64) (text : loaded instructions s.rip u) :
    LinkedReplay (family s.rip) a u (parentTrace copyGeneratorHeight u) (execute copyGeneratorHeight u) ∧
      Crypto.X25519.Invert.X86_64.CopyResult (step (globalAddress 0x1581) u)
        (execute copyGeneratorHeight u) .rdx .rsp 0x28 0xa0 4 := by
  rw [height_copy_definition]
  exact h.address_copy_replay 0x240 0x17c8 0x1581 0x28 0xa0 4 (fun _ => 4) (fun _ => 8)
    (by decide) (by decide) (by decide) pc live sp text (height_copy_definition ▸ preparation_sites.2.2.2.1)

theorem Entry.initialize_replay {s u : Cpu} {a : Authority} (h : Entry s a)
    (pc : u.rip = s.rip + 0x186#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64) (text : loaded instructions s.rip u) :
    LinkedReplay (family s.rip) a u (parentTrace initializeScalarOne u) (execute initializeScalarOne u) ∧
      Initialized u (execute initializeScalarOne u) := by
  have effect := initialize_effect u live
  let code := h.executable .verify
  exact ⟨path_replay preparation_sites.1 pc text ⟨code.code, code.separate⟩
    (h.initialize_grants live sp) (effect.live.trans live), effect⟩

end Discv5.Imported.Secp256k1Verify.X86_64
