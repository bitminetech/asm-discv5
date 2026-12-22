import ImportedProofs.Discv5PacketEncode.RISCV64Checked

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement Stable view savedGpr)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : Machine} {linked : LinkedImage} {base : Address} {p : Placement}

structure RestorePlatform (linked : LinkedImage) (p : Placement) (initial start : Machine) (base : Address) : Prop where
  ready : ∀ t, Stable p start t → t.mem = start.mem → Ready linked p t base (link initial)
  user : start.regs.get? .cur_privilege = some .User
  readAddress : ∀ t, Stable p start t → ∀ addr, (stack initial).Contains addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run t = .ok (.Virtaddr addr) t
  dataProfile : ∀ t, Stable p start t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run t = .ok mode t
  stackReadRam : ∀ t, Stable p start t → ∀ a, Span (stack initial) a 8 → a.toNat % 8 = 0 →
    ReadAt (view p t) t a (p.physical a) 8 (.Load .Data)
  linkReg : initial.regs.get? .x1 = some (link initial)
  linkAligned : (link initial).toNat % 2 = 0

def rejectionOps (linked : LinkedImage) (base : Address) (s u : Machine) (choice : Choice) :=
  if choice = .invalid then
    (u,siteAt linked 158) :: exitTrace linked s (invalidStatus u base) base
  else exitTrace linked s u base

theorem rejected_run (valid : l.Valid i) (entry : SaveEntry linked p s base (link s))
    (region : ∀ t, Frame p s t → RouteReady linked p t base (link s))
    (data : GuardInputs p s l.head l.dest l.key l.message.base l.packet.base i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes))
    (distinct : DistinctSlots p s)
    (restore : ∀ u, Routing (initialArgs p base l s i) u → RestorePlatform linked p s u base)
    (failed : (l.statusChoice i).status ≠ 0#64) :
    let result := l.statusChoice i
    l.Correct i result ∧
    ∃ tr t, tr = rejectionOps linked base s (checkedState linked p base l s i) (l.statusChoice i) ∧
      BodyReplay linked base (link s) s (checkTrace linked p base l s i ++ tr) t ∧
      t.regs.get? .PC = some (link s) ∧ t.regs.get? .x10 = some result.status ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ k < 13, savedGpr t k = savedGpr s k) ∧
      t.regs.get? .x3 = s.regs.get? .x3 ∧ t.regs.get? .x4 = s.regs.get? .x4 ∧
      (∀ a : Address, ¬OwnsPhysical p s a → t.mem[a.toNat]? = s.mem[a.toNat]?) ∧
      ∃ v, Routing (initialArgs p base l s i) v ∧ Frame p v t ∧
        t = Bucket.RISCV64.advance (release s (restored s v base 13) base) (link s) := by
  let u := checkedState linked p base l s i
  obtain ⟨path,next,prior,verdict,correct⟩ := entry_contract valid entry region data
  refine ⟨correct,?_⟩
  have exit : ∃ tr v, tr ++ exitTrace linked s v base =
      rejectionOps linked base s u (l.statusChoice i) ∧
      BodyReplay linked base (link s) u tr v ∧
      Routing (initialArgs p base l s i) v ∧ v.regs.get? .PC = some (sitePC linked base 159) ∧
      v.regs.get? .x10 = some (l.statusChoice i).status := by
    cases h : l.statusChoice i <;> rw [h] at failed next verdict
    · have route := region _ (entry_path entry data).2.2.1
      obtain ⟨run,pc,status,r⟩ := invalid_path route prior next
      exact ⟨_,_,rfl,run,r,pc,status⟩
    · exact ⟨[],u,rfl,.done _,prior,next,verdict⟩
    · exact False.elim (failed rfl)
  obtain ⟨_,v,exactOps,gate,route,pc,status⟩ := exit
  obtain ⟨sp,same,words⟩ := saved_at_exit entry distinct l.head l.dest l.key l.message.base
    l.packet.base i.flag.toBitVec route
  have env := restore v route
  have post : RestoreEntry linked p s v base := ⟨env.ready,env.user,env.readAddress,
    env.dataProfile,env.stackReadRam,words,env.linkReg,env.linkAligned⟩
  obtain ⟨t,exactOut,run,returned,mem,target,code,ptr,regs⟩ := finish entry post pc sp
  have initial := (entry_path entry data).2.2.1
  have fixed (q : Register) (isFixed : q = .x3 ∨ q = .x4) :
      t.regs.get? q = s.regs.get? q := by
    rcases isFixed with rfl | rfl <;>
      exact (returned.stable.1.registers _ (by decide)).trans
        ((route.keeps _ (by decide)).trans (initial.stable.1.registers _ (by decide)))
  refine ⟨_,t,exactOps,path.append (gate.append run),target,code.trans status,ptr,regs,
    fixed .x3 (.inl rfl),fixed .x4 (.inr rfl),?_,v,route,returned,exactOut⟩
  intro a out
  rw [mem,same]
  exact (setup entry).2.2.2.outside a out

end Discv5.PacketEncode.RISCV64
