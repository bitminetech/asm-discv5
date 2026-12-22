import ImportedProofs.Secp256k1Sign.StepHeaderARM64
import ImportedProofs.Secp256k1Sign.StepBody

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def headerPath (s : State) : List Instr :=
  gateCode ++ if limit s ≤ position s then [] else itemPath (remaining s) (sizeWord s)

theorem header_prefix (l : LinkLayout) (s : State) :
    ((instructions l).drop 22).take (headerPath s).length = headerPath s := by
  unfold headerPath itemPath
  split_ifs <;> rfl

theorem classify (s : State) (base : Word) (pc : s.pc = base+88)
    {b p n} (pending : Pending s.mem.read8 (position s) (limit s) b p n)
    (read : ∀ k, k+8 ≤ n → k%8 = 0 →
      s.mem.canRead (position s + BitVec.ofNat 64 k) 8 = true) :
    let t := runDecoded (headerPath s) s
    Kept (s.writeReg64 .x0 3) t ∧ classified base t (head b p n) := by
  let u := runDecoded gateCode s
  obtain ⟨ip,k⟩ := gate_effect s base pc
  have mem : u.mem = s.mem := k.memory
  have pos : position u = position s := k.position
  have stop : limit u = limit s := k.limit
  have left : remaining u = remaining s := by rw [remaining,remaining,pos,stop]
  have same : sizeWord u = sizeWord s := k.size
  rw [← pending.inspect (word_view s.mem _ _)]
  unfold headerPath
  rw [run_append]
  by_cases done : limit s ≤ position s
  · rw [if_pos done,inspect,if_pos done]
    rw [if_pos done] at ip
    exact ⟨k,ip⟩
  rw [if_neg done]
  rw [if_neg done] at ip
  have grant : readHeader u := by
    intro enough
    rw [left,remaining,pending.left] at enough
    rw [mem,pos]
    exact ⟨by simpa using read 0 (by omega) (by decide),read 8 enough (by decide)⟩
  obtain ⟨j,result⟩ := item_effect u base ip (by rw [pos,stop]; exact done) grant
  rw [left,same] at j result
  rw [mem,pos,stop] at result
  exact ⟨k.trans j,result⟩

end Discv5.Step.ARM64
