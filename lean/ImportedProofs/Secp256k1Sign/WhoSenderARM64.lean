import ImportedProofs.Secp256k1Sign.WhoSampleARM64
namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}


structure SenderCopy (l : LinkLayout) (s : State) (i : Input) (j : Nat) (u : State) : Prop
    extends Sending s i j u where
  pc : u.pc = target l s.pc .copyId
  back : continuation u = s.pc + 328
  dst : destination u = i.layout.outgoingId.base
  src : source u = i.layout.sourceId.base
  len : size u = 32

theorem Sending.copy_id (h : Sending s i j v) (ip : v.pc = s.pc + 312)
    (l : LinkLayout) :
    SenderCopy l s i j (invokeSite l .copyId v) ∧
    ∀ p, held i p → (invokeSite l .copyId v).mem.read8 p = v.mem.read8 p := by
  obtain ⟨pc,live,mem,sp,work,slot,state,ch,header,a,b,c⟩ := prepare_copy_id v
  rw [h.header,show i.layout.header.base = i.layout.scratch.base + 1200 from rfl,BitVec.add_assoc] at a
  rw [h.state] at b
  have pos : (runDecoded copyIdArgs v).pc = s.pc + 324 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : runDecoded (block l (.call .copyId)) (runDecoded copyIdArgs v) =
      ((runDecoded copyIdArgs v).writeReg64 .lr ((runDecoded copyIdArgs v).pc + 4)).setPC
        (target l s.pc .copyId) :=
    call_effect l .copyId s.pc _ pos
  rw [invokeSite,copy_id_decoded,call]
  generalize runDecoded copyIdArgs v = z at *
  refine ⟨⟨⟨sp.trans h.stack,live.trans h.live,slot.trans h.slot,state.trans h.state,
    work.trans h.work,header.trans h.header,ch.trans h.chosen⟩,
    rfl,?_,a,b,?_⟩,?_⟩
  · change z.pc + 4 = s.pc + 328
    rw [pos,BitVec.add_assoc]; rfl
  · change (z.readReg64 .x2).toNat = 32
    rw [c]; rfl
  · intro p _
    exact congrArg (fun m : Memory => m.read8 p) mem

theorem SenderCopy.leave {tr} (h : SenderCopy l s i j u)
    (entry : Entry u) (run : Completed u v tr) :
    Sending s i j v ∧ v.pc = s.pc + 328 ∧
    Copied id u.mem.read8 v.mem.read8
      i.layout.outgoingId.base i.layout.sourceId.base 32 := by
  have abi := _root_.ARM64.discv5_copy.equal.abi u v tr entry run
  have keep (r : BitVec 5) (lo : 18 ≤ r.toNat) : v.regs.read r = u.regs.read r := by
    have eq := congrArg (fun t : State => t.regs.read r) abi.2
    have a : r ≠ 0#5 := by intro e; subst r; contradiction
    have b : r ≠ 1#5 := by intro e; subst r; contradiction
    have c : r ≠ 2#5 := by intro e; subst r; contradiction
    have f : r ≠ 3#5 := by intro e; subst r; contradiction
    simpa [Copy.ARM64.kept,Arm64.RegFile.read,a,b,c,f] using eq
  have copied := copy_effect entry run h.len
  rw [h.dst,h.src] at copied
  exact ⟨⟨(congrArg State.sp abi.2).trans h.stack,run.2.2,(keep 19 (by decide)).trans h.slot,
    (keep 20 (by decide)).trans h.state,
    (keep 28 (by decide)).trans h.work,(keep 21 (by decide)).trans h.header,
    (keep 22 (by decide)).trans h.chosen⟩,abi.1.trans h.back,copied⟩

end Discv5.OnWhoareyou.ARM64
