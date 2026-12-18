import ImportedProofs.Discv5OnHandshake.ARM64PutFrame
import ImportedProofs.Discv5PacketEncode.ARM64Platform

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.ARM64 (table slotData slotAddress context request endpointBytes needle endpoint readSlot)
open Arm64 (State)
open DeriveKeys.ARM64 (copy_octets)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : State}

open SessionPut.ExpectedARM64 (EntryPolicy Completed)
open PacketEncode.ARM64 (fixedRegs)

theorem put_run (v : l.Valid d) (arch : l.isa = .arm64)
    (call : AtChild base l q .put s) (work : q.work = l.scratch.base)
    (data : Cache l i s.mem) (keys : KeyBytes l i k s.mem)
    (entry : EntryPolicy (childPC base (targetChild .put)) (sitePC base (resumeSite .put)) s) :
    ∃ t xs, Completed (childPC base (targetChild .put)) (sitePC base (resumeSite .put)) s t xs ∧ xs.length ≤ 123269 ∧
      Resume base l q .put t ∧ fixedRegs t = fixedRegs s ∧
      t.readReg64 .x0 = (chosenSlot l i).base ∧
      Installed l i k s.mem t.mem := by
  have args := put_args call work
  have root := _root_.ARM64.discv5_session_put.equal
  obtain ⟨t,xs,done,limit,_⟩ := root.termination _ _ _ entry
  have effect := root.reference _ _ _ _ _ entry done
  have frame := root.memorySafety _ _ _ _ _ entry done
  obtain ⟨rest,saved⟩ := put_frame (t := t) v call args data frame.1
  obtain ⟨live,x18,pc,sp,_,regs⟩ := root.abi _ _ _ _ _ entry done
  have back : Back s t := ⟨pc,sp,live,regs 28 (by decide),regs 21 (by decide),
    regs 19 (by decide),regs 20 (by decide),regs 23 (by decide),regs 22 (by decide)⟩
  have platform := (root.effects _ _ _ _ _ entry done).2.2.2
  simp only [Prod.mk.injEq] at platform
  obtain ⟨vec,tls,fpsr,_⟩ := platform
  refine ⟨t,xs,done,limit,back.resume arch call,?_,effect.1.trans (put_selected args data),
    put_bytes args data keys effect,rest,saved⟩
  simp only [fixedRegs,vec,tls,fpsr,x18]

end Discv5.OnHandshake.ARM64
