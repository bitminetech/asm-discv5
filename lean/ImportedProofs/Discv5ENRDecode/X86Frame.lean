import ImportedProofs.Discv5ENRDecode.X86Exit
import ImportedProofs.Discv5ENRDecode.X86SavedMemory

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.HMACSHA256.X86_64 (saveSlots savedBase returnSlots popInstruction releaseFrame release_step)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted callerEnter data_grants_append CodeAuthority)
open Crypto.Kzg.FrMul.X86_64 (restore_grants pushInstruction push_grants)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

private theorem push_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a (slots.map pushInstruction) s) :
    DataGrants a (slots.map pushInstruction) s := by
  induction slots generalizing s with
  | nil => exact trivial
  | cons slot rest ih => exact ⟨grants.1, ih _ grants.2⟩


theorem entry_grants {s : Cpu} {a : Authority} (live : s.ms = none)
    (slots : ∀ off, off + 8 ≤ 48 → DataPermitted a ⟨true, savedBase s + BitVec.ofNat 64 off, 8⟩) :
    DataGrants a entry s := by
  have reserves : DataGrants a (saveSlots.map pushInstruction) s :=
    push_data _ _ (push_grants saveSlots (savedBase s) s live (BitVec.sub_add_cancel _ _).symm slots)
  unfold entry callerEnter
  rw [data_grants_append, data_grants_append]
  exact ⟨⟨reserves, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem entry_replay {base : Val} {layout : LinkLayout} {s : Cpu} {a : Authority}
    (pc : s.rip = base) (live : s.ms = none)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (slots : ∀ off, off + 8 ≤ 48 → DataPermitted a ⟨true, savedBase s + BitVec.ofNat 64 off, 8⟩) :
    LinkedReplay (family base layout) a s (parentTrace entry s) (execute entry s) :=
  path_replay (entry_supported layout) (by simpa using pc)
    image code (entry_grants live slots) (entry_effect s live).live

private theorem restore_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a (slots.map popInstruction ++ [returnInstr]) s) :
    DataGrants a (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => exact grants
  | cons item rest ih => exact ⟨grants.1, ih _ grants.2⟩


theorem leave_grants {initial s : Cpu} {a : Authority} (live : s.ms = none)
    (stack : s.regs.get .rsp = initial.regs.get .rsp - 104#64)
    (slots : ∀ j, j + 8 ≤ 56 → DataPermitted a ⟨false, savedBase initial + BitVec.ofNat 64 j, 8⟩) :
    DataGrants a leave s := by
  change DataGrants a
    (⟨.bin .add .q (.reg .rsp) (.imm 56#64), 4⟩ :: (returnSlots.map popInstruction ++ [returnInstr])) s
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ live]
  apply restore_data
  refine restore_grants returnSlots (savedBase initial) 0 (releaseFrame s 56 4)
    live ?_ (by decide +kernel) (by decide) ?_
  · change (s.regs.set .rsp (s.regs.get .rsp + 56#64)).get .rsp = _
    rw [Regs.get_set_same, stack, savedBase]
    bv_omega
  · intro j _ _ extent
    exact slots j extent

end Discv5.ENRDecode.X86_64
