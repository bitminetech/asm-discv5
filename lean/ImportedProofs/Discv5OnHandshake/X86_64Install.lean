import ImportedProofs.Discv5OnHandshake.X86_64PutEntry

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

theorem install {text : Word → Prop} {auth : SessionFind.X86_64.Authority}
    (v : l.Valid d) (arch : l.isa = .x86_64)
    (call : AtChild base l q .put s) (work : q.work = l.scratch.base)
    (data : Cache l i (byteView s.mem)) (keys : KeyBytes l i k (byteView s.mem))
    (host : PutHost l (sitePC base (resumeSite .put)) s auth text)
    (valid : (SessionPut.X86_64.ownCode s).Valid) :
    EntryPolicy auth (putGrants auth) (putGrants auth) (sitePC base (resumeSite .put)) s ∧
    ∃ t xs, Completed (sitePC base (resumeSite .put)) s t xs ∧ xs.length ≤ 157585 ∧
      Resume base l q .put t ∧ fixedRegs t = fixedRegs s ∧
      t.regs.rax = (chosenSlot l i).base ∧
      Installed l i k (byteView s.mem) (byteView t.mem) := by
  have entry := put_entry v arch call work data host valid
  exact ⟨entry,put_run v arch call work data keys entry⟩

end Discv5.OnHandshake.X86_64
