import Requirements.Discv5RandomX86_64

namespace X86_64.discv5_random
open Discv5.Random.X86_64 X86 Crypto.X86_64

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base sha d authority s t events e done
    exact (done.result e).functional
  · intro base sha d authority s t events e done
    exact (done.result e).abi
  · intro base sha d authority s t events e done
    exact ⟨(done.result e).frame,(done.native e).authorized e (done.1.symm ▸ public_reads_safe e)⟩
  · constructor
    · intro base sha d authority s e
      obtain ⟨t,events,done,result⟩ := completed_exists e
      exact ⟨t,events,done,result.abi⟩
    · intro base sha d authority s l r el er a b
      exact a.unique b
  · intro base sha d authority s t events e done env tick initial agreement
    have result := done.result e
    obtain ⟨m,ran,kept⟩ := (done.native e).schedule env tick initial agreement
    exact ⟨m,ran,kept,result.abi,scheduled_functional e result kept⟩
  · intro base sha d al ar l r a b el er le re agree ld rd
    have left := ld.result le
    have right := rd.result re
    exact ⟨ld.1.trans ((public_same le re agree).trans rd.1.symm),
      left.pc.trans (agree.returnWord.trans right.pc.symm),
      by rw [left.stack,right.stack,agree.stack]⟩
  · intro base sha d al ar l r a b el er le re ld rd key count length
    have left := ld.result le
    have right := rd.result re
    refine ⟨?_,?_⟩
    · rw [left.countValue,right.countValue,count,length]
    · intro i hi
      rw [left.outBytes i hi,right.outBytes i (length ▸ hi),key,count]
  · intro cost base sha d al ar l r a b el er le re agree ld rd
    rw [ld.1,rd.1,public_same le re agree]
  · intro base sha d authority s t events e done
    exact ⟨done.native e,(done.native e).platform⟩

end X86_64.discv5_random
