import ImportedProofs.Discv5RandomX86_64.Branches

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64
  (privateStack locals childStack geometry dataOwned_write access_subregion
   header_step load_step store_step move_step)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset memoryBytes32)
attribute [local irreducible] Mem.readSize Mem.writeSize

theorem prepared_forward (s : Cpu) (live : s.ms = none) :
    (prepared s).flags.df = s.flags.df := by
  simp [prepared,run,stageArgs,header_step,load_step,store_step,increment_step,counter_step,
    move_step,digest_pointer_step,live,Flags.inc,Flags.fromResult]

def callSite (base sha frame : Val) : Site :=
  ⟨130,⟨.call (.rel (sha - (base + 135#64))),5⟩,
    [⟨true,frame - 8#64,8⟩]⟩

theorem call_linked {base sha d authority orig s}
    (entry : Entry base sha d orig authority) (live : s.ms = none)
    (forward : s.flags.df = false) (pc : s.rip = base + 32#64)
    (sp : stack s = locals orig) (loaded : Loaded base d (prepared s).mem) :
    let e := (callSite base sha (locals orig)).event base
    Path base d (prepared s) [e] (childEntry base sha s) ∧
      Grant (scope base sha orig) e := by
  have destination : canonical sha = true := by
    have code := caller_region_contains_offset (imageRegion sha) entry.shaValid 0 (by change 0 < Crypto.X86_64.image.size; decide +kernel)
    exact entry.baseCanonical sha (Or.inl (Or.inr (Or.inl (by simpa [imageRegion] using code))))
  obtain ⟨i,iDecode,iStep⟩ := child_taken base sha d s live pc destination entry.linked
  have identified : i = (callSite base sha (locals orig)).instr :=
    Option.some.inj (iDecode.symm.trans entry.linked)
  subst i
  let i := (callSite base sha (locals orig)).instr
  obtain ⟨running,here,stackAt,_⟩ := prepared_regs s live
  have ip : (prepared s).rip = base + 130#64 := by
    rw [here,pc,BitVec.add_assoc]
    rfl
  have found : fetch base d (prepared s) = some i :=
    fetch_loaded base d (prepared s) 130 i ip (by decide) iDecode (by change 130 + 5 ≤ 183; decide) loaded
  have direction : (prepared s).flags.df = false := (prepared_forward s live).trans forward
  have operands : accesses i (prepared s) = some (callSite base sha (locals orig)).data := by
    unfold accesses
    rw [if_neg (by intro eq; cases congrArg Instr.op eq)]
    change some ([⟨true,(prepared s).regs.get .rsp - 8#64,8⟩] : List DataAccess) =
      some (callSite base sha (locals orig)).data
    rw [stackAt,show s.regs.get .rsp = locals orig from sp]
    rfl
  have writes : Discv5.Reseed.X86_64.dataOwned (scope base sha orig) (callSite base sha (locals orig)).data := by
    apply dataOwned_write
    intro p location
    have geo := geometry orig entry.stackBelow
    apply Or.inl
    apply geo.returnInside.contained
    obtain ⟨j,within,rfl⟩ := location
    exact caller_region_contains_offset _ geo.returnValid j within
  have support : Supported i := Or.inl (.call ⟨_,rfl⟩)
  have rest : Path base d (X86.step i (prepared s)) [] (childEntry base sha s) := by
    rw [iStep]
    exact .nil _
  have one := Path.cons running direction support found operands rest
  have grant := grant_at entry found writes
  simpa only [Site.event,callSite,ip] using (And.intro one grant)

theorem native_sha {base sha d authority orig s} (entry : Entry base sha d orig authority)
    (live : s.ms = none) (sp : stack s = locals orig) (state : s.regs.get .rbx = orig.regs.get .rdi)
    (loaded : ImageLoaded sha s.mem) :
    ∃ out events, NativeSerial sha (childEntry base sha s) out (message s) 64 authority events :=
  Crypto.X86_64.sha256.equal.referenceAndSafety.2 sha (childEntry base sha s)
    (message s) 64 authority (PermissionEntry_at entry live sp state loaded)

theorem sha_grants {base sha d authority orig s out events}
    (entry : Entry base sha d orig authority) (live : s.ms = none) (sp : stack s = locals orig)
    (native : NativeSerial sha (childEntry base sha s) out (message s) 64 authority events) :
    Audited (scope base sha orig) events := by
  let child := childEntry base sha s
  obtain ⟨_,_,atSP,atInput,atOutput⟩ := child_regs base sha s live
  have geo := geometry orig entry.stackBelow
  have stackBase : frameBase child = (privateStack orig).base := by
    unfold frameBase
    rw [show child.regs.get .rsp = stack s - 8#64 from atSP,
      sp,Discv5.Reseed.X86_64.locals,BitVec.sub_sub,BitVec.sub_sub]
    rfl
  have localPart (p : Val) (off width : Nat) (fits : off + width ≤ 152)
      (region : (Region.mk (locals orig + BitVec.ofNat 64 off) width).Contains p) :
      (privateStack orig).Contains p := by
    have valid := geo.localValid
    have right : (locals orig + BitVec.ofNat 64 off).toNat = (locals orig).toNat + off := by
      have bound : (locals orig).toNat + off < 2^64 := by
        have start := (locals orig).isLt
        change (locals orig).toNat + 152 ≤ 2^64 at valid
        by_cases atEnd : off = 152
        · subst off
          have top := Discv5.Reseed.X86_64.local_base_nat orig entry.stackBelow
          have beneath := entry.stackBelow
          have maximal := (orig.regs.get .rsp).isLt
          omega
        · omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega),
        Nat.mod_eq_of_lt bound]
    apply geo.localInside.contained
    change (locals orig + BitVec.ofNat 64 off).toNat ≤ p.toNat ∧ _ at region
    change (locals orig).toNat ≤ p.toNat ∧ p.toNat < (locals orig).toNat + 152
    change (locals orig + BitVec.ofNat 64 off).toNat ≤ p.toNat ∧
      p.toNat < (locals orig + BitVec.ofNat 64 off).toNat + width at region
    rw [right] at region
    omega
  have stackPart (p : Val) (near : (Region.mk (frameBase child) 504).Contains p) :
      (privateStack orig).Contains p := by
    rw [stackBase] at near
    change (privateStack orig).base.toNat ≤ p.toNat ∧ p.toNat < (privateStack orig).base.toNat + 504 at near
    change (privateStack orig).base.toNat ≤ p.toNat ∧ p.toNat < (privateStack orig).base.toNat + 664
    omega
  have inputPart (p : Val) (near : (inputRegion child 64).Contains p) :
      (privateStack orig).Contains p := by
    apply localPart p 0 64 (by decide)
    unfold inputRegion at near
    rw [show child.regs.get .rdi = stack s from atInput,sp] at near
    simpa using near
  have outputPart (p : Val) (near : (outputRegion child).Contains p) :
      (privateStack orig).Contains p := by
    apply localPart p 64 32 (by decide)
    unfold outputRegion at near
    rwa [show child.regs.get .rsi = stack s + 64#64 from atOutput,sp] at near
  have returnPart (p : Val) (near : (Region.mk (child.regs.get .rsp) 8).Contains p) :
      (privateStack orig).Contains p := by
    apply geo.returnInside.contained
    rwa [show child.regs.get .rsp = stack s - 8#64 from atSP,sp] at near
  intro e there
  have allowed := native.owned e there
  refine ⟨?_,?_,allowed.2.2.1,allowed.2.2.2⟩
  · intro p seen
    rcases allowed.1 p seen with (onInput | onCode | onReturn) | (onOutput | onStack)
    · exact Or.inr (Or.inl (inputPart p onInput))
    · exact Or.inl (Or.inr (Or.inl onCode))
    · exact Or.inr (Or.inl (returnPart p onReturn))
    · exact Or.inr (Or.inl (outputPart p onOutput))
    · exact Or.inr (Or.inl (stackPart p onStack))
  · intro p seen
    rcases allowed.2.1 p seen with onOutput | onStack
    · exact Or.inl (outputPart p onOutput)
    · exact Or.inl (stackPart p onStack)

theorem sha_regs {base sha s out}
    (live : s.ms = none) (result : CallResult (childEntry base sha s) out (message s)) :
    out.ms = none ∧ out.rip = base + 135#64 ∧ stack out = stack s ∧
      out.regs.get .rbx = s.regs.get .rbx ∧ out.regs.get .rbp = s.regs.get .rbp ∧
      out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .r13 = s.regs.get .r13 ∧
      out.regs.get .r14 = s.regs.get .r14 ∧ out.regs.get .r15 = s.regs.get .r15 := by
  obtain ⟨_,_,sp,_,_⟩ := child_regs base sha s live
  obtain ⟨_,_,_,_,_,b,p,c,d,e,f⟩ := prepared_regs s live
  refine ⟨result.live,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [result.pc,sp,child_return]
    rfl
  · unfold stack
    rw [result.stack,sp]
    exact BitVec.sub_add_cancel _ _
  · exact (result.saved ⟨0,by decide⟩).trans (by simpa [childEntry, Regs.get_set_ne] using b)
  · exact (result.saved ⟨1,by decide⟩).trans (by simpa [childEntry, Regs.get_set_ne] using p)
  · exact (result.saved ⟨2,by decide⟩).trans (by simpa [childEntry, Regs.get_set_ne] using c)
  · exact (result.saved ⟨3,by decide⟩).trans (by simpa [childEntry, Regs.get_set_ne] using d)
  · exact (result.saved ⟨4,by decide⟩).trans (by simpa [childEntry, Regs.get_set_ne] using e)
  · exact (result.saved ⟨5,by decide⟩).trans (by simpa [childEntry, Regs.get_set_ne] using f)

theorem sha_forward {base sha s out authority events} (live : s.ms = none)
    (native : NativeSerial sha (childEntry base sha s) out (message s) 64 authority events) :
    out.flags.df = s.flags.df :=
  (congrArg (fun x => x.2.2.2.2.2) native.platform).trans (prepared_forward s live)

theorem sha_memory {base sha d authority orig s out}
    (entry : Entry base sha d orig authority) (live : s.ms = none)
    (sp : stack s = locals orig)
    (call : CallResult (childEntry base sha s) out (message s)) (p : Val)
    (outside : ¬(privateStack orig).Contains p) :
    out.mem.read p = (childEntry base sha s).mem.read p := by
  obtain ⟨_,_,atStack,_,atOutput⟩ := child_regs base sha s live
  have geo := geometry orig entry.stackBelow
  apply call.frame p
  · intro there
    apply outside
    apply geo.localInside.contained
    unfold outputRegion at there
    rw [atOutput,sp] at there
    have localNat := Discv5.Reseed.X86_64.local_base_nat orig entry.stackBelow
    have original := (orig.regs.get .rsp).isLt
    have address : (locals orig + 64#64).toNat = (locals orig).toNat + 64 := by
      rw [BitVec.toNat_add,show (64#64).toNat = 64 by decide]
      exact Nat.mod_eq_of_lt (by omega)
    change (locals orig + 64#64).toNat ≤ p.toNat ∧
      p.toNat < (locals orig + 64#64).toNat + 32 at there
    change (locals orig).toNat ≤ p.toNat ∧ p.toNat < (locals orig).toNat + 152
    rw [address] at there
    omega
  · intro there
    apply outside
    apply geo.callStackInside.contained
    have place : frameBase (childEntry base sha s) = (privateStack orig).base := by
      unfold frameBase
      rw [atStack,sp,Discv5.Reseed.X86_64.locals,BitVec.sub_sub,BitVec.sub_sub]
      rfl
    rw [stackRegion,place] at there
    exact there

theorem sha_digest_byte {base sha s out}
    (live : s.ms = none) (call : CallResult (childEntry base sha s) out (message s))
    (i : Nat) (bound : i < 32) :
    out.mem.read (stack s + 64#64 + BitVec.ofNat 64 i) =
      ((Reference.block (sourceKey s) (counterWord s)).get! i).toBitVec := by
  obtain ⟨_,_,_,_,atOutput⟩ := child_regs base sha s live
  have eq := congrArg (fun v : Vector (BitVec 8) 32 => v[i]) call.digest
  rw [atOutput] at eq
  simp only [memoryBytes32,Vector.getElem_ofFn,byteView_read,Vector.getElem_map] at eq
  rw [eq, ← digest_reference]
  simp only [EthLib.Base.packBytes,ByteArray.get!]
  rw [getElem!_pos _ _ (by simpa using bound)]
  rfl

end Discv5.Random.X86_64
