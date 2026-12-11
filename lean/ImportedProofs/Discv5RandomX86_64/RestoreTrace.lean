import ImportedProofs.Discv5RandomX86_64.Prologue

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Discv5.Reseed.X86_64
  (locals originalReturn deallocate restoreReg ret restoreInstructions restore deallocate_step
   pop_step ret_step dataOwned_nil dataOwned_read)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
attribute [local irreducible] Mem.readSize Mem.writeSize

def restoreSites (frame : Val) : List Site :=
  [⟨168,deallocate,[]⟩,
   ⟨172,restoreReg .r15 2,[⟨false,frame + 104#64,8⟩]⟩,
   ⟨174,restoreReg .r14 2,[⟨false,frame + 112#64,8⟩]⟩,
   ⟨176,restoreReg .r13 2,[⟨false,frame + 120#64,8⟩]⟩,
   ⟨178,restoreReg .r12 2,[⟨false,frame + 128#64,8⟩]⟩,
   ⟨180,restoreReg .rbp 1,[⟨false,frame + 136#64,8⟩]⟩,
   ⟨181,restoreReg .rbx 1,[⟨false,frame + 144#64,8⟩]⟩,
   ⟨182,ret,[⟨false,frame + 152#64,8⟩]⟩]

theorem supports_deallocate : Supported deallocate :=
  Or.inl (.scalar ⟨.bin .add .q (.reg .rsp) (.imm 104),rfl⟩)

theorem supports_pop (r : GPR) (n : Nat) : Supported (restoreReg r n) :=
  Or.inl (.scalar ⟨.pop r,rfl⟩)

theorem supports_ret : Supported ret := Or.inl (.scalar ⟨.ret,rfl⟩)

theorem pop_access (s : Cpu) (r : GPR) (n : Nat) :
    accesses (restoreReg r n) s = some [⟨false,s.regs.get .rsp,8⟩] := by
  unfold accesses
  rw [if_neg (by intro eq; cases congrArg Instr.op eq)]
  rfl

theorem ret_access (s : Cpu) :
    accesses ret s = some [⟨false,s.regs.get .rsp,8⟩] := by
  unfold accesses
  rw [if_neg (by intro eq; cases congrArg Instr.op eq)]
  rfl

theorem deallocate_access (s : Cpu) : accesses deallocate s = some [] := rfl

theorem locals_top (orig : Cpu) : locals orig + 152#64 = orig.regs.get .rsp := by
  simp [locals, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem restore_linear {base sha d authority orig s} (entry : Entry base sha d orig authority)
    (live : s.ms = none) (forward : s.flags.df = false) (pc : s.rip = base + 168#64)
    (sp : s.regs.get .rsp = locals orig) :
    Linear base d (scope base sha orig) s (restoreSites (locals orig)) := by
  have decoded := linked_restore (UInt8.ofNat (d.toNat/256^0))
    (UInt8.ofNat (d.toNat/256)) (UInt8.ofNat (d.toNat/256^2)) (UInt8.ofNat (d.toNat/256^3))
  rw [← linked_image] at decoded
  have atSite (idx pos : Nat) (i : Instr)
      (loc : (offsets.drop 39)[idx]? = some pos) (ins : restoreInstructions[idx]? = some i) :
      decode (image d) pos = some i := linked_at decoded idx pos loc ins
  have rights (off : Nat) (fits : off + 8 ≤ 152) :
      Discv5.Reseed.X86_64.dataOwned (scope base sha orig)
        [⟨false,locals orig + BitVec.ofNat 64 off,8⟩] :=
    dataOwned_read (fun p h => Or.inr (Or.inl (stack_access entry false off 8 fits p h)))
  have returnRights : Discv5.Reseed.X86_64.dataOwned (scope base sha orig)
        [⟨false,locals orig + 152#64,8⟩] := by
    rw [locals_top]
    apply dataOwned_read
    intro p h
    obtain ⟨off,bound,rfl⟩ := h
    exact Or.inl (Or.inr (Or.inr (Or.inl (caller_region_contains_offset _
      entry.returnValid off bound))))
  simp only [restoreSites,Linear]
  refine ⟨?_,?_,supports_deallocate,?_,by decide,atSite 0 _ _ rfl rfl,by decide,?_,dataOwned_nil _,?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_pop .r15 2,?_,by decide,atSite 1 _ _ rfl rfl,by decide,?_,rights 104 (by decide),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_pop .r14 2,?_,by decide,atSite 2 _ _ rfl rfl,by decide,?_,rights 112 (by decide),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_pop .r13 2,?_,by decide,atSite 3 _ _ rfl rfl,by decide,?_,rights 120 (by decide),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_pop .r12 2,?_,by decide,atSite 4 _ _ rfl rfl,by decide,?_,rights 128 (by decide),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_pop .rbp 1,?_,by decide,atSite 5 _ _ rfl rfl,by decide,?_,rights 136 (by decide),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_pop .rbx 1,?_,by decide,atSite 6 _ _ rfl rfl,by decide,?_,rights 144 (by decide),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_ret,?_,by decide,atSite 7 _ _ rfl rfl,by decide,?_,returnRights,?_⟩
  rotate_left 4
  exact True.intro
  all_goals simp [deallocate_step,pop_step,deallocate_access,pop_access,ret_access,
    live,forward,pc,sp,Flags.add,Flags.fromResult,BitVec.add_assoc,Regs.get_set_ne]

theorem restore_path {base sha d authority orig s} (entry : Entry base sha d orig authority)
    (live : s.ms = none) (forward : s.flags.df = false) (pc : s.rip = base + 168#64)
    (sp : s.regs.get .rsp = locals orig) (loaded : Loaded base d s.mem) :
    let trace := (restoreSites (locals orig)).map (Site.event base)
    Path base d s trace (restore s) ∧ Audited (scope base sha orig) trace :=
  linear_path entry s _ loaded (restore_linear entry live forward pc sp)

end Discv5.Random.X86_64
