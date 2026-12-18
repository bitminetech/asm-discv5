import ImportedProofs.Discv5OnHandshake.X86_64PutFrame
import ImportedProofs.Discv5PacketEncode.X86_64Platform

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.X86_64 (table slotData slotAddress context request endpointBytes needle endpoint)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open DeriveKeys.X86_64 (copy_octets)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Cpu}

open SessionPut.ExpectedX86_64 (EntryPolicy Completed)
open PacketEncode.X86_64 (fixedRegs)

theorem put_run {auth : SessionFind.X86_64.Authority} {g h : Copy.X86_64.Grants}
    (v : l.Valid d) (arch : l.isa = .x86_64)
    (call : AtChild base l q .put s) (work : q.work = l.scratch.base)
    (data : Cache l i (byteView s.mem)) (keys : KeyBytes l i k (byteView s.mem))
    (entry : EntryPolicy auth g h (sitePC base (resumeSite .put)) s) :
    ∃ t xs, Completed (sitePC base (resumeSite .put)) s t xs ∧ xs.length ≤ 157585 ∧
      Resume base l q .put t ∧ fixedRegs t = fixedRegs s ∧
      t.regs.rax = (chosenSlot l i).base ∧
      Installed l i k (byteView s.mem) (byteView t.mem) := by
  have args := put_args call work
  have root := _root_.X86_64.discv5_session_put.equal
  obtain ⟨t,xs,done,limit,_⟩ := root.termination _ _ _ _ _ entry
  have effect := root.reference _ _ _ _ _ _ _ entry done
  have frame := root.memorySafety _ _ _ _ _ _ _ entry done
  obtain ⟨rest,saved⟩ := put_frame (t := t) v call args data frame.1
  obtain ⟨⟨pc,sp,bx,bp,r12,r13,r14,r15,_⟩,live⟩ := root.abi _ _ _ _ _ _ _ entry done
  have back : Back s t := ⟨pc,sp,live,r15,r12,bx,bp,r14,r13⟩
  have platform := (root.effects _ _ _ _ _ _ _ entry done).2.2.2
  simp only [Prod.mk.injEq] at platform
  obtain ⟨xmm,mmx,csr,fs,gs,df,_⟩ := platform
  refine ⟨t,xs,done,limit,back.resume arch call,?_,effect.1.trans (put_selected args data),
    put_bytes args data keys effect,rest,saved⟩
  simp only [fixedRegs,Crypto.X86_64.platformState,xmm,mmx,csr,fs,gs,df]

end Discv5.OnHandshake.X86_64
