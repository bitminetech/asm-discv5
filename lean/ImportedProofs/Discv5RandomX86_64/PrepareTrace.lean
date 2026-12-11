import ImportedProofs.Discv5RandomX86_64.Prologue

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64
  (privateStack locals adr header load store move header_step load_step store_step move_step
   dataOwned_write dataOwned_read dataOwned_nil access_subregion)
open Crypto.ARM64.Imported (DataAccess)
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
attribute [local irreducible] Mem.readSize Mem.writeSize

def stageSites (frame state : Val) : List Site :=
  [⟨32,Discv5.Reseed.X86_64.header 0 64 8,[⟨true,frame,8⟩]⟩,
   ⟨40,Discv5.Reseed.X86_64.header 8 24 9,[⟨true,frame + 8#64,8⟩]⟩,
   ⟨49,Discv5.Reseed.X86_64.header 16 40 9,[⟨true,frame + 16#64,8⟩]⟩,
   ⟨58,load .rbx 112 4,[⟨false,state + 112#64,8⟩]⟩,
   ⟨62,store 24,[⟨true,frame + 24#64,8⟩]⟩,
   ⟨67,load .rbx 120 4,[⟨false,state + 120#64,8⟩]⟩,
   ⟨71,store 32,[⟨true,frame + 32#64,8⟩]⟩,
   ⟨76,load .rbx 128 7,[⟨false,state + 128#64,8⟩]⟩,
   ⟨83,store 40,[⟨true,frame + 40#64,8⟩]⟩,
   ⟨88,load .rbx 136 7,[⟨false,state + 136#64,8⟩]⟩,
   ⟨95,store 48,[⟨true,frame + 48#64,8⟩]⟩,
   ⟨100,load .rbx 144 7,[⟨false,state + 144#64,8⟩]⟩,
   ⟨107,store 56,[⟨true,frame + 56#64,8⟩]⟩,
   ⟨112,advanceCounter,[]⟩,
   ⟨115,writeCounter,[⟨true,state + 144#64,8⟩]⟩,
   ⟨122,move .rdi .rsp,[]⟩,
   ⟨125,digestPointer,[]⟩]

theorem supports_header (off val : Val) (n : Nat) : Supported (Discv5.Reseed.X86_64.header off val n) :=
  Or.inl (.scalar ⟨.mov .q (.mem (adr .rsp off)) (.imm val),rfl⟩)

theorem supports_load (src : GPR) (off : Val) (n : Nat) : Supported (load src off n) :=
  Or.inl (.scalar ⟨.mov .q (.reg .rax) (.mem (adr src off)),rfl⟩)

theorem supports_store (off : Val) : Supported (store off) :=
  Or.inl (.scalar ⟨.mov .q (.mem (adr .rsp off)) (.reg .rax),rfl⟩)

theorem supports_write_counter : Supported writeCounter :=
  Or.inl (.scalar ⟨.mov .q (.mem (adr .rbx 144)) (.reg .rax),rfl⟩)

theorem supports_increment : Supported advanceCounter :=
  Or.inl (.scalar ⟨.count true .q (.reg .rax),rfl⟩)

theorem supports_digest_pointer : Supported digestPointer :=
  Or.inl (.scalar ⟨.lea .q .rsi (adr .rsp 64),rfl⟩)

theorem header_access (s : Cpu) (off val : Val) (n : Nat) :
    accesses (Discv5.Reseed.X86_64.header off val n) s = some [⟨true,s.regs.get .rsp + off,8⟩] := by
  unfold accesses
  rw [if_neg (by intro eq; cases congrArg Instr.op eq)]
  simp [Discv5.Hash.X86_64.accesses, Discv5.Reseed.X86_64.header, dataAccesses, operandAccess,adr,Ea.addr,Ea.offset]

theorem load_access (s : Cpu) (src : GPR) (off : Val) (n : Nat) :
    accesses (load src off n) s = some [⟨false,s.regs.get src + off,8⟩] := by
  unfold accesses
  rw [if_neg (by intro eq; cases congrArg Instr.op eq)]
  simp [Discv5.Hash.X86_64.accesses, load, dataAccesses, operandAccess,adr,Ea.addr,Ea.offset]

theorem store_access (s : Cpu) (off : Val) :
    accesses (store off) s = some [⟨true,s.regs.get .rsp + off,8⟩] := by
  unfold accesses
  rw [if_neg (by intro eq; cases congrArg Instr.op eq)]
  simp [Discv5.Hash.X86_64.accesses, store, dataAccesses, operandAccess,adr,Ea.addr,Ea.offset]

theorem counter_access (s : Cpu) :
    accesses writeCounter s = some [⟨true,counter s,8⟩] := by
  simp [accesses, selectSize, Discv5.Hash.X86_64.accesses, writeCounter, dataAccesses,
    operandAccess,adr,Ea.addr,Ea.offset,counter]

theorem inc_access (s : Cpu) : accesses advanceCounter s = some [] := rfl

theorem digest_access (s : Cpu) : accesses digestPointer s = some [] := rfl

theorem key_word_owned {base sha d authority orig}
    (entry : Entry base sha d orig authority) (off : Nat) (fits : off + 8 ≤ 32) :
    Discv5.Reseed.X86_64.dataOwned (scope base sha orig)
      [⟨false,(keyState orig).base + BitVec.ofNat 64 off,8⟩] := by
  apply dataOwned_read
  intro p there
  exact Or.inl (Or.inr (Or.inr (Or.inr
    (access_subregion _ entry.keyValid false off 8 fits p there))))

theorem counter_word_owned {base sha d authority orig}
    (entry : Entry base sha d orig authority) (writes : Bool) :
    Discv5.Reseed.X86_64.dataOwned (scope base sha orig)
      [⟨writes,(countState orig).base,8⟩] := by
  have contains (p : Val) (seen : DataByte ⟨writes,(countState orig).base,8⟩ p) :=
    access_subregion _ entry.countValid writes 0 8 (by change 0 + 8 ≤ 8; decide) p
      (by simpa using seen)
  cases writes
  · exact dataOwned_read (fun p h => Or.inr (Or.inr (Or.inl (contains p h))))
  · exact dataOwned_write (fun p h => Or.inr (Or.inl (contains p h)))

theorem stage_linear {base sha d authority orig s} (entry : Entry base sha d orig authority)
    (live : s.ms = none) (forward : s.flags.df = false) (pc : s.rip = base + 32#64)
    (sp : stack s = locals orig) (state : s.regs.get .rbx = orig.regs.get .rdi) :
    Linear base d (scope base sha orig) s (stageSites (locals orig) (orig.regs.get .rdi)) := by
  have decoded := linked_prepare (UInt8.ofNat (d.toNat/256^0))
    (UInt8.ofNat (d.toNat/256)) (UInt8.ofNat (d.toNat/256^2)) (UInt8.ofNat (d.toNat/256^3))
  rw [← linked_image] at decoded
  have atSite (idx pos : Nat) (i : Instr)
      (loc : ((offsets.drop 12).take 17)[idx]? = some pos) (ins : stageArgs[idx]? = some i) :
      decode (image d) pos = some i := linked_at decoded idx pos loc ins
  have saved : s.regs.get .rsp = locals orig := sp
  simp only [stageSites, Linear]
  refine ⟨?_,?_,supports_header _ _ _,?_,by decide,atSite 0 _ _ rfl rfl,by decide,?_,(by simpa using stack_word_owned entry 0 (by decide)),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_header _ _ _,?_,by decide,atSite 1 _ _ rfl rfl,by decide,?_,stack_word_owned entry 8 (by decide),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_header _ _ _,?_,by decide,atSite 2 _ _ rfl rfl,by decide,?_,stack_word_owned entry 16 (by decide),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_load _ _ _,?_,by decide,atSite 3 _ _ rfl rfl,by decide,?_,(by simpa [keyState, BitVec.add_assoc] using key_word_owned entry 0 (by decide)),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_store _,?_,by decide,atSite 4 _ _ rfl rfl,by decide,?_,stack_word_owned entry 24 (by decide),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_load _ _ _,?_,by decide,atSite 5 _ _ rfl rfl,by decide,?_,(by simpa [keyState, BitVec.add_assoc] using key_word_owned entry 8 (by decide)),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_store _,?_,by decide,atSite 6 _ _ rfl rfl,by decide,?_,stack_word_owned entry 32 (by decide),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_load _ _ _,?_,by decide,atSite 7 _ _ rfl rfl,by decide,?_,(by simpa [keyState, BitVec.add_assoc] using key_word_owned entry 16 (by decide)),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_store _,?_,by decide,atSite 8 _ _ rfl rfl,by decide,?_,stack_word_owned entry 40 (by decide),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_load _ _ _,?_,by decide,atSite 9 _ _ rfl rfl,by decide,?_,(by simpa [keyState, BitVec.add_assoc] using key_word_owned entry 24 (by decide)),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_store _,?_,by decide,atSite 10 _ _ rfl rfl,by decide,?_,stack_word_owned entry 48 (by decide),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_load _ _ _,?_,by decide,atSite 11 _ _ rfl rfl,by decide,?_,counter_word_owned entry false,?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_store _,?_,by decide,atSite 12 _ _ rfl rfl,by decide,?_,stack_word_owned entry 56 (by decide),?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_increment,?_,by decide,atSite 13 _ _ rfl rfl,by decide,?_,dataOwned_nil _,?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_write_counter,?_,by decide,atSite 14 _ _ rfl rfl,by decide,?_,counter_word_owned entry true,?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_move _ _,?_,by decide,atSite 15 _ _ rfl rfl,by decide,?_,dataOwned_nil _,?_⟩
  rotate_left 4
  refine ⟨?_,?_,supports_digest_pointer,?_,by decide,atSite 16 _ _ rfl rfl,by decide,?_,dataOwned_nil _,?_⟩
  rotate_left 4
  exact True.intro
  all_goals
    simp [header_step, load_step, store_step, increment_step, counter_step, move_step,
        header_access, load_access, store_access, inc_access,
        counter_access, move_access, digest_access, pc, live, forward, saved, state,
        counter, BitVec.add_assoc, Flags.inc, Flags.fromResult, Regs.get_set_ne]

theorem stage_path {base sha d authority orig s} (entry : Entry base sha d orig authority)
    (live : s.ms = none) (forward : s.flags.df = false) (pc : s.rip = base + 32#64)
    (sp : stack s = locals orig) (state : s.regs.get .rbx = orig.regs.get .rdi)
    (loaded : Loaded base d s.mem) :
    let trace := (stageSites (locals orig) (orig.regs.get .rdi)).map (Site.event base)
    Path base d s trace (prepared s) ∧ Audited (scope base sha orig) trace :=
  linear_path entry s _ loaded (stage_linear entry live forward pc sp state)

end Discv5.Random.X86_64
