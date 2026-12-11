import ImportedProofs.Discv5RandomX86_64.Linear

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64
  (privateStack locals savedMemory save allocate move save_step allocate_step move_step
    dataOwned_write dataOwned_nil)
open Crypto.ARM64.Imported (DataAccess)

def prologueSites (frame : Val) : List Site :=
  [⟨0,save .rbx 1,[⟨true,frame + 144#64,8⟩]⟩,
   ⟨1,save .rbp 1,[⟨true,frame + 136#64,8⟩]⟩,
   ⟨2,save .r12 2,[⟨true,frame + 128#64,8⟩]⟩,
   ⟨4,save .r13 2,[⟨true,frame + 120#64,8⟩]⟩,
   ⟨6,save .r14 2,[⟨true,frame + 112#64,8⟩]⟩,
   ⟨8,save .r15 2,[⟨true,frame + 104#64,8⟩]⟩,
   ⟨10,allocate,[]⟩, ⟨14,move .rbx .rdi,[]⟩,
   ⟨17,move .rbp .rsi,[]⟩, ⟨20,move .r12 .rdx,[]⟩]

theorem supports_save (r : GPR) (n : Nat) : Supported (save r n) :=
  Or.inl (.scalar ⟨.push r,rfl⟩)

theorem supports_allocate : Supported allocate :=
  Or.inl (.scalar ⟨.bin .sub .q (.reg .rsp) (.imm 104),rfl⟩)

theorem supports_move (dst src : GPR) : Supported (move dst src) :=
  Or.inl (.scalar ⟨.mov .q (.reg dst) (.reg src),rfl⟩)

theorem save_access (s : Cpu) (r : GPR) (n : Nat) :
    accesses (save r n) s = some [⟨true,s.regs.get .rsp - 8#64,8⟩] := by
  unfold accesses
  rw [if_neg]
  · rfl
  · intro eq
    cases congrArg Instr.op eq

theorem allocate_access (s : Cpu) : accesses allocate s = some [] := rfl

theorem move_access (s : Cpu) (dst src : GPR) :
    accesses (move dst src) s = some [] := by
  unfold accesses
  rw [if_neg]
  · rfl
  · intro eq
    cases congrArg Instr.op eq

theorem stack_word_owned {base sha d authority orig}
    (entry : Entry base sha d orig authority) (off : Nat) (fits : off + 8 ≤ 152) :
    Discv5.Reseed.X86_64.dataOwned (scope base sha orig)
      [⟨true,locals orig + BitVec.ofNat 64 off,8⟩] :=
  dataOwned_write (fun p h => Or.inl (stack_access entry true off 8 fits p h))

set_option maxRecDepth 32768
set_option maxHeartbeats 3600000

theorem prologue_linear {base sha d authority orig} (entry : Entry base sha d orig authority) :
    Linear base d (scope base sha orig) orig (prologueSites (locals orig)) := by
  have decoded := linked_prologue (UInt8.ofNat (d.toNat/256^0))
    (UInt8.ofNat (d.toNat/256)) (UInt8.ofNat (d.toNat/256^2)) (UInt8.ofNat (d.toNat/256^3))
  rw [← linked_image] at decoded
  have atSite (idx pos : Nat) (i : Instr)
      (loc : (offsets.take 10)[idx]? = some pos) (ins : prologue[idx]? = some i) :
      decode (image d) pos = some i := linked_at decoded idx pos loc ins
  have rights (off : Nat) (fits : off + 8 ≤ 152) :=
    stack_word_owned entry off fits
  have pc := entry.ip
  have live := entry.live
  have forward := entry.forward
  simp only [prologueSites, Linear]
  repeat' first
    | exact True.intro
    | exact supports_save _ _
    | exact supports_allocate
    | exact supports_move _ _
    | exact dataOwned_nil _
    | exact rights 144 (by decide)
    | exact rights 136 (by decide)
    | exact rights 128 (by decide)
    | exact rights 120 (by decide)
    | exact rights 112 (by decide)
    | exact rights 104 (by decide)
    | exact atSite 0 _ _ rfl rfl
    | exact atSite 1 _ _ rfl rfl
    | exact atSite 2 _ _ rfl rfl
    | exact atSite 3 _ _ rfl rfl
    | exact atSite 4 _ _ rfl rfl
    | exact atSite 5 _ _ rfl rfl
    | exact atSite 6 _ _ rfl rfl
    | exact atSite 7 _ _ rfl rfl
    | exact atSite 8 _ _ rfl rfl
    | exact atSite 9 _ _ rfl rfl
    | (apply And.intro)
  all_goals first
    | decide +kernel
    | simp [save_step, allocate_step, move_step, save_access, allocate_access, move_access,
        pc, live, forward, locals, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        Flags.sub, Flags.fromResult, Regs.get_set_ne]

theorem prologue_path {base sha d authority orig} (entry : Entry base sha d orig authority) :
    Path base d orig ((prologueSites (locals orig)).map (Site.event base)) (run prologue orig) ∧
      Audited (scope base sha orig) ((prologueSites (locals orig)).map (Site.event base)) :=
  linear_path entry orig _ entry.loaded (prologue_linear entry)

theorem prologue_forward (s : Cpu) (live : s.ms = none) :
    (run prologue s).flags.df = s.flags.df := by
  simp [run, prologue, save_step, allocate_step, move_step, live, Flags.sub, Flags.fromResult]

end Discv5.Random.X86_64
