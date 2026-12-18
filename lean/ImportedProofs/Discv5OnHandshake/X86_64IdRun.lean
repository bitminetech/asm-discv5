import ImportedProofs.Discv5OnHandshake.X86_64IdEntry

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout)
open ENRDecode (CheckedRecord)
open Discv5.Model.ByteEqual.X86_64
open Discv5.Requirements.ByteEqual.X86_64
open PacketEncode.X86_64 (fixedRegs)
open X86
open Crypto.X86_64 (byteView)

set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {r : CheckedRecord} {s t : Cpu} {g : Authority}

theorem compare_live (entry : Entry g s) :
    ∃ t xs, Completed s t xs ∧ xs.length = retirementBudget s ∧ t.ms = none := by
  have loop : canonical (s.rip + 5#64) = true :=
    (entry.codeExecutable _ (Bucket.X86_64.offset_in entry.codeExtentValid
      (i := 5) (by change 5 < Model.ByteEqual.Image.x86_64Bytes.length; decide))).2
  have exitPC : canonical (s.rip + 29#64) = true :=
    (entry.codeExecutable _ (Bucket.X86_64.offset_in entry.codeExtentValid
      (i := 29) (by change 29 < Model.ByteEqual.Image.x86_64Bytes.length; decide))).2
  obtain ⟨run,sz,_,ret,_,_,live,_⟩ :=
    replay_returns s entry.loaded entry.running loop exitPC entry.returnCanonical
  exact ⟨_,_,⟨run,ret⟩,sz,live⟩

theorem id_run (v : l.Valid d) (arch : l.isa = .x86_64)
    (call : AtChild base l q .equal s) (work : q.work = l.scratch.base)
    (pair : IdPair l i r (byteView s.mem)) (host : IdHost g l s) :
    Entry g s ∧ ∃ t xs, Completed s t xs ∧ xs.length = 295 ∧
      Resume base l q .equal t ∧ fixedRegs t = fixedRegs s ∧ t.mem = s.mem ∧
      t.regs.rax = identityBit i r := by
  have entry := id_entry v arch call work host
  have root := _root_.X86_64.discv5_equal.equal
  obtain ⟨t,xs,run,budget,live⟩ := compare_live entry
  have value := root.reference _ _ _ _ entry run
  rw [id_value call work pair] at value
  rw [retirementBudget,(id_args call work).2.2] at budget
  obtain ⟨pc,sp,⟨bx,bp,r12,r13,r14,r15⟩,mem,df,xmm,mmx,csr,fs,gs,_⟩ := root.abi _ _ _ _ entry run
  have back : Back s t := ⟨pc,sp,live,r15,r12,bx,bp,r14,r13⟩
  refine ⟨entry,t,xs,run,budget,back.resume arch call,?_,mem,value⟩
  exact Prod.ext fs (Prod.ext gs (Prod.ext xmm (Prod.ext csr (Prod.ext mmx df))))

end Discv5.OnHandshake.X86_64
