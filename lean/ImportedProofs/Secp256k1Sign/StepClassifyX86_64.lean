import ImportedProofs.Secp256k1Sign.StepHeaderX86_64
import ImportedProofs.Secp256k1Sign.StepBody
import Proofs.X86_64.Memory64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open Crypto.X86_64 (byteView byteView_read64)

theorem qword_view (m : Mem) (a : Val) (n : Nat) :
    WordView m.read (m.readSize .q) a n := by
  intro k fit al j hj
  rw [byteView_read64]
  exact word_view (byteView m) a n k fit al j hj

def headerPath (s : Cpu) : List Instr :=
  gateCode ++ if limit s ≤ position s then [] else itemPath (remaining s) (sizeWord s)

theorem classify (s : Cpu) (base : Val) (pc : s.rip = base+77)
    (live : s.ms = none) (full : canonical (base+491) = true) (fail : canonical (base+710) = true)
    {b p n} (pending : Pending s.mem.read (position s) (limit s) b p n) :
    let t := execute (headerPath s) s
    Preserved (checking s) t ∧ classified base t (head b p n) := by
  let u := execute gateCode s
  obtain ⟨ip,on,mem,df,regs⟩ := gate_effect s base pc live full
  have k : Preserved (checking s) u := by
    refine ⟨on,mem,df,?_⟩
    have eq : u.regs = (checking s).regs := regs
    rw [eq]
    rfl
  have pos : position u = position s := k.position
  have stop : limit u = limit s := by
    have sp : u.regs.rsp = s.regs.rsp := by rw [k.regs]; rfl
    unfold limit
    rw [sp,k.memory]
    rfl
  have left : remaining u = remaining s := by rw [remaining,remaining,pos,stop]
  have same : sizeWord u = sizeWord s := k.size
  rw [← pending.inspect (qword_view s.mem _ _)]
  unfold headerPath
  rw [execute_append]
  by_cases done : limit s ≤ position s
  · rw [if_pos done,inspect,if_pos done]
    rw [if_pos (show limit s ≤ s.regs.r15 from done)] at ip
    exact ⟨k,ip⟩
  rw [if_neg done]
  rw [if_neg (show ¬limit s ≤ s.regs.r15 from done)] at ip
  obtain ⟨j,result⟩ := item_effect u base ip on fail (by rw [pos,stop]; exact done)
  rw [left,same] at j result
  rw [k.memory,pos,stop] at result
  exact ⟨k.trans j,result⟩

end Discv5.Step.X86_64
