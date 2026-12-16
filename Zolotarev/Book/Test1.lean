module
public import Zolotarev.Book.Polynomials
public import Zolotarev.Book.Cone
@[expose] public section

namespace Zolotarev.Book

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16384 in
theorem test1 : Pascal.cone 36 29 polynomials.2.1 polynomials.2.2.1 polynomials.2.2.2 = true := by
  decide +kernel

end Zolotarev.Book
